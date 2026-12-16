-- Prove2me | Theorems.hex_6d.hex_14.Thm_DenserPlanarSC_trigger_scan_pair_step
-- name    : DenserPlanarSC.trigger_scan_pair_step
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T08:40:04.713487+00:00
-- url     : https://prove2.me/theorems/6d140aa4-137b-5e80-963e-1b49b3a37ffb
-- title:
--   Propagating a two-wire scan flag through a gap with one clean wire
-- statement:
--   Represent an incoming scan flag by $B\lor H$. After selected bit $A$ and an ordered gap $G$ of unselected data bits, the new flag is
--   $$R=\bigvee_{i\in G}s_i\ \lor\ (s_A\land(s_B\lor s_H)).$$
--   Assume the wires $A,B,H,d,z,e$ and the gap entries are distinct. Only $z$ must start at zero. Wire $d$ is a future output with unknown contents, and $e$ is the protected enable.
--
--   Construct preparation and undo circuits $C,D$ each costing at most $|G|+4$ Toffolis and never targeting $e$. For every input $s$ with $s_z=0$, preparation gives a state $u$ agreeing with $s$ outside the gap and $z$. Require $u_z\lor u_{\mathrm{head}(G)}=R$, using $z$ as the head for an empty gap. For any wire $t$ outside $G$ and $z,A,B,H$, and any bit $v$, undo on $u$ with $t$ toggled by $v$ must give $s$ with the same toggle. This includes $t=d$.
--
--   This transition uses a gap input as part of the carry representation, so the number of clean wires consumed by the step is independent of the gap length.
-- source:
--   Derived carry transition for DenserPlanarSC.trigger_scan, Low et al., arXiv:2605.30455v1, Appendix E.1. Conditional workspace related to Khattar and Gidney, arXiv:2407.17966, Fig. 3.

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC
theorem trigger_scan_pair_step (w : ℕ) (gs : List (Fin w)) (A B H d z e : Fin w)
    (hn : (A::B::H::d::z::e::gs).Nodup) :
    ∃ C D : List (RGate w),
      (∀ g ∈ C ++ D, (match g with
        | .not t => t | .cnot _ t => t | .toffoli _ _ t => t | .andUncompute _ _ t => t) ≠ e) ∧
      toffoliCount C ≤ gs.length + 4 ∧ toffoliCount D ≤ gs.length + 4 ∧
      ∀ s : Fin w → Bool, s z = false →
      ∃ u : Fin w → Bool, evalCircuit C s = some u ∧
        (u z || u (gs.headD z)) = (gs.any s || (s A && (s B || s H))) ∧
        ∀ t, t ∉ gs → t ≠ z → u t = s t ∧
          (t ≠ A → t ≠ B → t ≠ H → ∀ b,
            evalCircuit D (xorWire u t b) = some (xorWire s t b)) := by sorry
end DenserPlanarSC

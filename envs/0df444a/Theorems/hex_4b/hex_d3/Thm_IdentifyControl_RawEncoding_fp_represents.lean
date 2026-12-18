-- Prove2me | Theorems.hex_4b.hex_d3.Thm_IdentifyControl_RawEncoding_fp_represents
-- name    : IdentifyControl.RawEncoding.fp_represents
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:00:35.749482+00:00
-- url     : https://prove2.me/theorems/4bd3c013-2fe5-5deb-b76e-f23f46d4694e
-- title:
--   The raw pipeline represents the reductions of Theorems C.1 and C.2
-- statement:
--   The raw pipeline represents the typed reductions of Theorems C.1 and C.2.
--
--   Let $\varphi$ be a DNF formula and $\psi$ its preprocessed form (two new $x$- and two new $y$-variables, as in Theorem C.1). Let $(D_\psi, s, t, \mathcal F_\psi)$ be the Forbidden Pairs Path Interdiction instance built from $\psi$ in the proof of Theorem C.1, with pair list $L_1$. Then there is a list `allE` listing every arc of $D_\psi$, such that:
--
--   1. the raw instance $\mathrm{s1}(\mathrm{rawpre}(\mathrm{dataQ}(\varphi)))$ represents $(D_\psi, s, t, L_1, \emptyset)$;
--   2. the raw instance $\mathrm{st2}(\mathrm{s1}(\mathrm{rawpre}(\mathrm{dataQ}(\varphi))))$ represents the three-copies instance of Theorem C.2, namely
--   $$
--   \bigl(D_2,\ (0, s),\ (2, t),\ L_2,\ \bar E = \text{the arcs of copy } 2\bigr),
--   $$
--   where $D_2$ consists of three copies of $D_\psi$ and $L_2$ is the pair list of Theorem C.2 built along `allE`.
--
--   Here "represents" means that the raw arcs are the images of the typed arcs under an injective node numbering and a complete duplicate-free arc enumeration, the raw pairs are the positions of the typed pairs, and the raw flags mark exactly the arcs of $\bar E$.
--
--   This connects the typed reductions of Theorems C.1 and C.2 with their raw implementation, which is computable in polynomial time.
--
--   **Formalization Note** "Represents" is `RepAt` of the definition `IdentifyControl_RawEncoding`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proofs of Theorems C.1 (pp. 21-22) and C.2 (pp. 22-24); the constructions are those of the definitions IdentifyControl_PathInterdiction, IdentifyControl_ThreeCopies, IdentifyControl_RawEncoding and IdentifyControl_RawEncodingFP

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_8c.hex_ee.Def_IdentifyControl_PathInterdiction
import Definitions.hex_63.hex_56.Def_IdentifyControl_ThreeCopies
import Definitions.hex_a3.hex_a8.Def_IdentifyControl_RawEncoding

set_option autoImplicit false

open IdentifyControl IdentifyControl.ThreeCopies IdentifyControl.PathInterdiction BudgetCoreExchange

namespace IdentifyControl.RawEncoding

theorem fp_represents (φ : DNF) :
    ∃ allE : List (AE (pre φ)), (∀ e, e ∈ allE) ∧
      (∃ (ι : NV (pre φ) → ℕ) (enum : List (AE (pre φ))),
        RepAt (Dψ (pre φ)) .s .t (L1 (pre φ)) (fun _ => false) ι enum (s1 (rawpre (dataQ φ)))) ∧
      ∃ (ι : Fin 3 × NV (pre φ) → ℕ) (enum : List (Fin 3 × AE (pre φ))),
        RepAt (D2 (Dψ (pre φ)) .s .t) (0, .s) (2, .t) (L2 (Dψ (pre φ)) allE (L1 (pre φ)))
          (fun x => decide (x.1 = 2)) ι enum (st2 (s1 (rawpre (dataQ φ)))) := by sorry

end IdentifyControl.RawEncoding

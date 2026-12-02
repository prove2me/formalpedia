-- Prove2me | Theorems.hex_d6.hex_dc.Thm_HKOT23_BHH_twoLevel_mulVec_pair
-- name    : HKOT23.BHH.twoLevel_mulVec_pair
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:51:24.646417+00:00
-- url     : https://prove2.me/theorems/d6dcbc5c-7700-5605-a680-36402f6a5d08
-- title:
--   Action of a two-level matrix on the selected coordinate pair
-- statement:
--   Let $\alpha$ be finite and let $e:\{0,1\}\hookrightarrow\alpha$ select two distinct coordinates. Let $U\in\mathbb C^{2\times2}$ and $W\in\mathbb C^{\alpha\times\alpha}$ satisfy $W_{e(t),e(u)}=U_{tu}$ and $W_{xy}=\delta_{xy}$ whenever $x$ or $y$ lies outside the selected pair. For every $v\in\mathbb C^\alpha$ and $t\in\{0,1\}$,
--   $$(Wv)_{e(t)}=\bigl(U(v\circ e)\bigr)_t.$$
--
--   This links an embedded two-level matrix to its explicit two-dimensional action.
-- source:
--   Local Lean source: `Solutions/HKOT23TwoLevelAction.lean`, lines 9–33 (module `Solutions.HKOT23TwoLevelAction`). Circuit-construction support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2), using the exact controlled-gate and local-gate methods of Barenco et al. (https://arxiv.org/abs/quant-ph/9503016).

import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.twoLevel_mulVec_pair {α : Type*} [Fintype α] [DecidableEq α]
    (e : Bool ↪ α) (U : Matrix Bool Bool ℂ) (W : Matrix α α ℂ)
    (hpair : ∀ t u,W (e t) (e u)=U t u)
    (hoff : ∀ x y,x ∉ Set.range e ∨ y ∉ Set.range e → W x y=(1:Matrix α α ℂ) x y)
    (v : α → ℂ) (t : Bool) :
    (W*ᵥv) (e t)=(U*ᵥ(v ∘ e)) t := by sorry

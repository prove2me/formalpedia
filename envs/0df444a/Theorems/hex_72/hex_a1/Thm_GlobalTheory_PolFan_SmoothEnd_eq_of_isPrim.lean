-- Prove2me | Theorems.hex_72.hex_a1.Thm_GlobalTheory_PolFan_SmoothEnd_eq_of_isPrim
-- name    : GlobalTheory.PolFan.SmoothEnd.eq_of_isPrim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:09:04.644982+00:00
-- url     : https://prove2.me/theorems/72a13304-ca79-5e3c-9da5-2bed6165b6a4
-- title:
--   Smooth End: eq of is Prim
-- statement:
--   The Smooth End construction uses the eq of is Prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSmoothAdmissibleFanOfCellMultOneCMField.lean#L37-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSmoothAdmissibleFanOfCellMultOneCMField.lean#L37-L77

import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_44.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumMulEqOfSumToRealEq
import Definitions.hex_2e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictFaceOfSmoothConePolyhedralFanStatement
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.SmoothEnd
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X] {m : ℕ}
omit [Module.Finite O X]

theorem GlobalTheory.PolFan.SmoothEnd.eq_of_isPrim {x y : LinearMap.BilinForm ℤ X} (hx : x ∈ balForms bar X) (hy : y ∈ balForms bar X)
    (px : IsPrim bar ⟨x, hx⟩) (py : IsPrim bar ⟨y, hy⟩) {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (h : (k : ℤ) • x = (n : ℤ) • y) : x = y := by sorry

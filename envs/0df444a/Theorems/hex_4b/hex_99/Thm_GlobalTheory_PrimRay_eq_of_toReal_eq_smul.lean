-- Prove2me | Theorems.hex_4b.hex_99.Thm_GlobalTheory_PrimRay_eq_of_toReal_eq_smul
-- name    : GlobalTheory.PrimRay.eq_of_toReal_eq_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:30:59.657196+00:00
-- url     : https://prove2.me/theorems/4b997471-eff1-5cc6-870b-7b6845999f27
-- title:
--   Prim Ray: eq of to Real eq smul
-- statement:
--   The Prim Ray construction uses the eq of to Real eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimitiveIntBilinFormEqOfPositiveRealRay.lean#L7-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrimitiveIntBilinFormEqOfPositiveRealRay.lean#L7-L61

import Mathlib
import Definitions.hex_e1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPosRatMultipleOfPosRealMultipleIntFormStatement
import Definitions.hex_e7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimitiveIntBilinFormEqOfPositiveRealRay
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PrimRay

theorem GlobalTheory.PrimRay.eq_of_toReal_eq_smul : ∀ {X : Type} [AddCommGroup X] (x y : LinearMap.BilinForm ℤ X) (d : ℝ), 0 < d →
  (∀ (k : ℕ) (β' : LinearMap.BilinForm ℤ X), (k : ℤ) • β' = x → k = 1) → (∀ (k : ℕ) (β' : LinearMap.BilinForm ℤ X), (k : ℤ) • β' = y → k = 1) →
  toReal x = d • toReal y → x = y ∧ d = 1 := by sorry

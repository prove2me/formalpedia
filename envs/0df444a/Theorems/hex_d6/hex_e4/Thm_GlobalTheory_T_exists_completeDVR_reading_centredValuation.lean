-- Prove2me | Theorems.hex_d6.hex_e4.Thm_GlobalTheory_T_exists_completeDVR_reading_centredValuation
-- name    : GlobalTheory.T.exists_completeDVR_reading_centredValuation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T05:38:22.185133+00:00
-- url     : https://prove2.me/theorems/d6e4a833-b16e-5313-80ab-f1f7d050614f
-- title:
--   T: exists complete DVR reading centred Valuation
-- statement:
--   The T construction uses the exists complete DVR reading centred Valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteDVRReadingCentredValuationStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteDVRReadingCentredValuationStatement.lean#L14-L15

import Mathlib
import Definitions.hex_ce.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDVRReadingCentredValuation
import Mathlib
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiAt
import Definitions.hex_d4.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDVRReadingCentredValuationStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_completeDVR_reading_centredValuation : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CharZero R] (ν : Valuation R (WithZero (Multiplicative ℤ))), (∀ a, ν a ≤ 1) → (∀ a ∈ IsLocalRing.maximalIdeal R, ν a < 1) → (∀ a, ν a = 0 → a = 0) → ∃ (T : Formalism.L2.Pj.CDVR) (g : R →+* T.V) (ρ : ℝ), 0 < ρ ∧ Function.Injective g ∧ (∀ a ∈ IsLocalRing.maximalIdeal R, g a ∈ IsLocalRing.maximalIdeal T.V) ∧ ∀ a, ν a ≠ 0 → -((WithZero.log (ν a) : ℤ) : ℝ) = ρ * (Formalism.L2.Pj.vV T.V (algebraMap T.V T.Fr (g a)) : ℝ) := by sorry

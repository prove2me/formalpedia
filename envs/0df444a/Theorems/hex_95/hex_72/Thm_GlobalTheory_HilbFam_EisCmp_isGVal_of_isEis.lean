-- Prove2me | Theorems.hex_95.hex_72.Thm_GlobalTheory_HilbFam_EisCmp_isGVal_of_isEis
-- name    : GlobalTheory.HilbFam.EisCmp.isGVal_of_isEis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:03:26.608394+00:00
-- url     : https://prove2.me/theorems/95726dd1-4a65-566d-83c5-3bc6ff8d8d73
-- title:
--   Eis Cmp: is GVal of is Eis
-- statement:
--   The Eis Cmp construction uses the is GVal of is Eis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHilbertEisensteinLatticeValueOfEisensteinSerie.lean#L117-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHilbertEisensteinLatticeValueOfEisensteinSerie.lean#L117-L139

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_4a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbertEisensteinLatticeValueOfEisensteinSerie
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_a8.hex_14.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OmegaFactorization_eisClass_mk
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_1e.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory.LatVal (Sz)
open GlobalTheory.LatJet (EisExp IsEis FR)
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (LatPair latRel eisClass eisTerm latPt eisClass_mk)
open GlobalTheory GlobalTheory.HilbFam GlobalTheory.HilbFam.EisCmp
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HilbFam.EisCmp.isGVal_of_isEis : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ) (𝔞 𝔟 : Frac F) (G : (Emb F → ℂ) → ℂ)
    (w : Emb F → ℂ), Even k → IsEis 𝔞 𝔟 k G → w ∈ upperHalf F →
    IsGVal k (split 𝔞 𝔟 0) w 1 (((2 * Real.pi * Complex.I) ^ Module.finrank ℚ F) ^ k * G w) := by sorry

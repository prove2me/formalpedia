-- Prove2me | Theorems.hex_ab.hex_e0.Thm_GlobalTheory_CoefCoord_norm_unit
-- name    : GlobalTheory.CoefCoord.norm_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T15:02:08.030337+00:00
-- url     : https://prove2.me/theorems/abe0b6a6-a787-5aff-816a-d3ca7ea6800d
-- title:
--   Coef Coord: norm unit
-- statement:
--   The Coef Coord construction uses the norm unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegral.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegral.lean#L24-L33

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_b0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegral
import Theorems.hex_5c.hex_54.Thm_Formalism_MainNotions_BridgeLemVR_norm_unit
import Theorems.hex_d6.hex_4e.Thm_Formalism_MainNotions_ExistsIdealDenominator_norm_unit
import Theorems.hex_68.hex_90.Thm_GlobalTheory_BetaAdd_norm_unit
import Theorems.hex_d8.hex_90.Thm_GlobalTheory_CoefEmbed_norm_unit
import Theorems.hex_bf.hex_08.Thm_GlobalTheory_DatUniq_norm_unit
import Theorems.hex_9a.hex_cd.Thm_GlobalTheory_Ex_IntVal_norm_unit
import Theorems.hex_e7.hex_a9.Thm_GlobalTheory_PeriodBalance_norm_unit
import Theorems.hex_48.hex_ba.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_norm_unit
import Theorems.hex_66.hex_53.Thm_GlobalTheory_UnitTheta_norm_unit
import Theorems.hex_43.hex_14.Thm_GlobalTheory_ZH_GeoModel_norm_unit
import Theorems.hex_24.hex_65.Thm_GlobalTheory_ZH_PsiForm_norm_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries
open GlobalTheory GlobalTheory.CoefCoord
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CoefCoord.norm_unit (c : Coef l) (u : c.Oˣ) : ‖((u : c.O) : PadicAlgCl l)‖ = 1 := by sorry

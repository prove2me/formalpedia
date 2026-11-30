-- Prove2me | Theorems.hex_d4.hex_25.Thm_GlobalTheory_GaloisInputCompare_norm_le_one_of_isIntegral
-- name    : GlobalTheory.GaloisInputCompare.norm_le_one_of_isIntegral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:11:04.500913+00:00
-- url     : https://prove2.me/theorems/d4258c20-adef-44c6-b407-7279cf3a6da9
-- title:
--   Galois Input Compare: norm le one of is Integral
-- statement:
--   The Galois Input Compare construction uses the norm le one of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GaloisAdmissibleIffRepPureAvatar.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GaloisAdmissibleIffRepPureAvatar.lean#L13-L18

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_9e.hex_38.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_GaloisRepresentations
import Definitions.hex_19.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisAdmissibleIffRepPureAvatar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaloisInputCompare
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations.At GlobalTheory.IndefiniteRowSideFullHecke.GaloisRepresentations
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.GaloisInputCompare.norm_le_one_of_isIntegral {K : Type} [NormedField K] [IsUltrametricDist K] {x : K} (hx : IsIntegral ℤ x) :
    ‖x‖ ≤ 1 := by sorry

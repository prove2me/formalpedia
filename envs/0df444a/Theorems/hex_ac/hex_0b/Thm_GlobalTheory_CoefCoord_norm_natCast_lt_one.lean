-- Prove2me | Theorems.hex_ac.hex_0b.Thm_GlobalTheory_CoefCoord_norm_natCast_lt_one
-- name    : GlobalTheory.CoefCoord.norm_natCast_lt_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T15:30:40.650935+00:00
-- url     : https://prove2.me/theorems/ac0b91bb-f053-59d1-91cd-e0275e24f725
-- title:
--   Coef Coord: norm nat Cast lt one
-- statement:
--   The Coef Coord construction uses the norm nat Cast lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegral.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormLeOneOfIsIntegral.lean#L35-L37

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ZetaSysUOfHalves
import Definitions.hex_b0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegral
import Theorems.hex_10.hex_56.Thm_PI_InvTopW_norm_natCast_lt_one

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

theorem GlobalTheory.CoefCoord.norm_natCast_lt_one : ‖((l : ℕ) : PadicAlgCl l)‖ < 1 := by sorry

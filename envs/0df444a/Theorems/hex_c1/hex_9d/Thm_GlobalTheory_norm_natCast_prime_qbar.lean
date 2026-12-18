-- Prove2me | Theorems.hex_c1.hex_9d.Thm_GlobalTheory_norm_natCast_prime_qbar
-- name    : GlobalTheory.norm_natCast_prime_qbar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:08:17.788484+00:00
-- url     : https://prove2.me/theorems/c19da07a-694b-5bf2-bc85-79e806d1d56c
-- title:
--   Global Theory: norm nat Cast prime qbar
-- statement:
--   The Global Theory construction uses the norm nat Cast prime qbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlgebraMapPadicIntQbarContinuous.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AlgebraMapPadicIntQbarContinuous.lean#L37-L41

import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapPadicIntQbarContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.norm_natCast_prime_qbar (l : ℕ) [Fact l.Prime] :
    ‖((l : ℕ) : Qbar l)‖ < 1 := by sorry

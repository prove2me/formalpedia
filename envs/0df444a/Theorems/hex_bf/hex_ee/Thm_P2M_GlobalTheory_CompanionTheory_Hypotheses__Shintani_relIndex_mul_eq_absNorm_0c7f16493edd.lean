-- Prove2me | Theorems.hex_bf.hex_ee.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_relIndex_mul_eq_absNorm_0c7f16493edd
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_relIndex_mul_eq_absNorm_0c7f16493edd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:36.25936+00:00
-- url     : https://prove2.me/theorems/bfeed614-3421-5b57-979e-5b3f9b6c9d30
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani rel Index mul eq abs Norm 0c7f16493edd: P2 M Global Theory Companion Theory Hypotheses  Shintani rel Index mul eq abs Norm 0c7f16493edd
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani rel Index mul eq abs Norm 0c7f16493edd construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani rel Index mul eq abs Norm 0c7f16493edd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L32-L39

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_23.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifference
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_relIndex_mul_eq_absNorm_0c7f16493edd (𝔠 𝔟 : Ideal (𝓞 F)) (hb : 𝔟 ≠ ⊥) :
    (𝔠 * 𝔟).toAddSubgroup.relIndex 𝔟.toAddSubgroup = Ideal.absNorm 𝔠 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«relIndex_mul_eq_absNorm» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_relIndex_mul_eq_absNorm_0c7f16493edd

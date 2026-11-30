-- Prove2me | Theorems.hex_73.hex_7a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_prod_real_embeddings_eq_absNorm_5084c2be36ce
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_prod_real_embeddings_eq_absNorm_5084c2be36ce
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:03:42.20614+00:00
-- url     : https://prove2.me/theorems/737a8544-73d8-4344-a69d-7491b525c39c
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani prod real embeddings eq abs Norm 5084c2be36ce: P2 M Global Theory Companion Theory Hypotheses  Shintani prod real embeddings eq abs Norm 5084c2
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani prod real embeddings eq abs Norm 5084c2be36ce construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani prod real embeddings eq abs Norm 5084c2be36ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L122-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L122-L130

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_prod_real_embeddings_eq_absNorm_5084c2be36ce [IsTotallyReal F] [Fintype (F →+* ℝ)] (x : 𝓞 F) (hx : TotPos F (x : F)) :
    ∏ σ : F →+* ℝ, σ (x : F) = ((Ideal.absNorm (Ideal.span {x}) : ℕ) : ℝ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«prod_real_embeddings_eq_absNorm» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_prod_real_embeddings_eq_absNorm_5084c2be36ce

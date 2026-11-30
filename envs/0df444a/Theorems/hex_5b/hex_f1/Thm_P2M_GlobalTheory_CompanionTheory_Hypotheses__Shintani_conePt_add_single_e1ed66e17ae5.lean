-- Prove2me | Theorems.hex_5b.hex_f1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_conePt_add_single_e1ed66e17ae5
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_conePt_add_single_e1ed66e17ae5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:08:58.852365+00:00
-- url     : https://prove2.me/theorems/5bf1b7b5-1b7a-5adc-acb1-597672b85149
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani cone Pt add single e1ed66e17ae5: P2 M Global Theory Companion Theory Hypotheses  Shintani cone Pt add single e1ed66e17ae5
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani cone Pt add single e1ed66e17ae5 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani cone Pt add single e1ed66e17ae5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L22-L30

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_conePt_add_single_e1ed66e17ae5 {r : ℕ} (y : 𝓞 F) (v : Fin r → 𝓞 F) (m : Fin r → ℕ) (i : Fin r) (e : ℕ) :
    conePt y v (m + (Pi.single i e : Fin r → ℕ)) = conePt y v m + (e : 𝓞 F) * v i := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«conePt_add_single» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_conePt_add_single_e1ed66e17ae5

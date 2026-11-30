-- Prove2me | Theorems.hex_9e.hex_1a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coneTerm_eq_absNorm_cpow_52a3d41d379c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coneTerm_eq_absNorm_cpow_52a3d41d379c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:14:10.306492+00:00
-- url     : https://prove2.me/theorems/9e1aa688-a0be-5e4a-908a-453bfce2d669
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani cone Term eq abs Norm cpow 52a3d41d379c: P2 M Global Theory Companion Theory Hypotheses  Shintani cone Term eq abs Norm cpow 52a3d41d379c
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani cone Term eq abs Norm cpow 52a3d41d379c construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani cone Term eq abs Norm cpow 52a3d41d379c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L145-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaTwistedEntireDifference.lean#L145-L154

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coneTerm_eq_absNorm_cpow_52a3d41d379c [IsTotallyReal F] [Fintype (F →+* ℝ)] {r : ℕ} {y : 𝓞 F} {v : Fin r → 𝓞 F}
    (hy : TotPos F (y : F)) (hv : ∀ i, TotPos F (v i : F)) (s : ℂ) (m : Fin r → ℕ) :
    coneTerm (fun (σ : F →+* ℝ) i => σ (v i : F)) (fun σ => σ (y : F)) s m =
      ((Ideal.absNorm (Ideal.span {conePt y v m}) : ℕ) : ℂ) ^ (-s) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«coneTerm_eq_absNorm_cpow» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_coneTerm_eq_absNorm_cpow_52a3d41d379c

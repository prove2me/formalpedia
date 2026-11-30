-- Prove2me | Theorems.hex_76.hex_d5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_mem_openCone_scale_65e5127d5489
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_mem_openCone_scale_65e5127d5489
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:09:10.69604+00:00
-- url     : https://prove2.me/theorems/76d5d1fe-ad3b-5354-b327-c3d719d894e9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani mem open Cone scale 65e5127d5489: P2 M Global Theory Companion Theory Hypotheses  Shintani mem open Cone scale 65e5127d5489
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani mem open Cone scale 65e5127d5489 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani mem open Cone scale 65e5127d5489 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L160-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L160-L174

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_mem_openCone_scale_65e5127d5489 {r : ℕ} {v : Fin r → F} {N : ℕ} (hN : 0 < N) {u : Fin r → F} (hu : ∀ i, u i = (N : F) * v i) {x : F} :
    x ∈ openCone u ↔ x ∈ openCone v := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«mem_openCone_scale» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_mem_openCone_scale_65e5127d5489

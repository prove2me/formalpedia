-- Prove2me | Theorems.hex_b5.hex_16.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Gens_map_sum_ratSmul_c7e41716cee5
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Gens_map_sum_ratSmul_c7e41716cee5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:43.23522+00:00
-- url     : https://prove2.me/theorems/b516281d-3e0e-4b3c-8a01-d9a9c8d971ff
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Gens map sum rat Smul c7e41716cee5: P2 M Global Theory Companion Theory Hypotheses  Shintani Gens map sum rat Smul c7e41716cee5
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Gens map sum rat Smul c7e41716cee5 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Gens map sum rat Smul c7e41716cee5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsTotallyPositiveBasisPositiveCoords.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsTotallyPositiveBasisPositiveCoords.lean#L13-L17

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_76.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TotallyRealFieldDenseEmbeddingsStatement
import Definitions.hex_78.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CardRealEmbeddingsEqFinrankStatement
import Definitions.hex_c0.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NearIdentityMatrixPositiveSolutionStatement
import Definitions.hex_93.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsTotallyPositiveBasisPositiveCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Gens

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Gens_map_sum_ratSmul_c7e41716cee5 {F κ : Type} [Field F] [Fintype κ] (σ : F →+* ℝ) (q : κ → ℚ) (v : κ → F) :
    σ (∑ i, q i • v i) = ∑ i, σ (v i) * (q i : ℝ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Gens».«map_sum_ratSmul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Gens_map_sum_ratSmul_c7e41716cee5

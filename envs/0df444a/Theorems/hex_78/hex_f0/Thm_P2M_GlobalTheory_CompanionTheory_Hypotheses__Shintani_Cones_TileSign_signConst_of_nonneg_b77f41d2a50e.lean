-- Prove2me | Theorems.hex_78.hex_f0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_TileSign_signConst_of_nonneg_b77f41d2a50e
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_TileSign_signConst_of_nonneg_b77f41d2a50e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:08:45.496721+00:00
-- url     : https://prove2.me/theorems/78f03ca0-6490-54e9-93ff-a0750984d700
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Tile Sign sign Const of nonneg b77f41d2a50e: P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Tile Sign sign Const of nonne
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Tile Sign sign Const of nonneg b77f41d2a50e construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Tile Sign sign Const of nonneg b77f41d2a50e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SimplicialConeTilesSign.lean#L17-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SimplicialConeTilesSign.lean#L17-L37

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_31.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComboNotMemSpan
import Definitions.hex_ac.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SimplicialConeTilesSign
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
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones.TileSign
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_TileSign_signConst_of_nonneg_b77f41d2a50e (l : V →ₗ[ℚ] ℚ) (s : Finset V) (h : ∀ v ∈ s, 0 ≤ l v) : SignConst l (coneOn s) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Cones».«TileSign».«signConst_of_nonneg» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_TileSign_signConst_of_nonneg_b77f41d2a50e

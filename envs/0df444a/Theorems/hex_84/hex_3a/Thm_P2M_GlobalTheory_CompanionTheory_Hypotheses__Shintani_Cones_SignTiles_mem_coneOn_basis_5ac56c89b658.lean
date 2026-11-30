-- Prove2me | Theorems.hex_84.hex_3a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_SignTiles_mem_coneOn_basis_5ac56c89b658
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_SignTiles_mem_coneOn_basis_5ac56c89b658
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:16:23.385663+00:00
-- url     : https://prove2.me/theorems/843a621e-fe8c-4f38-a5a1-e6879b89add1
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Sign Tiles mem cone On basis 5ac56c89b658: P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Sign Tiles mem cone On basis 5a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Sign Tiles mem cone On basis 5ac56c89b658 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Sign Tiles mem cone On basis 5ac56c89b658 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SimplicialConeTiling.lean#L85-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SimplicialConeTiling.lean#L85-L121

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_7d.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SimplicialConeTilesSignStatement
import Definitions.hex_49.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SimplicialConeTiling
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones.SignTiles
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_SignTiles_mem_coneOn_basis_5ac56c89b658 [DecidableEq V] {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ V) (x : V) :
    x ∈ coneOn (Finset.univ.image b) ↔ ∀ i, 0 < b.repr x i := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Cones».«SignTiles».«mem_coneOn_basis» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_SignTiles_mem_coneOn_basis_5ac56c89b658

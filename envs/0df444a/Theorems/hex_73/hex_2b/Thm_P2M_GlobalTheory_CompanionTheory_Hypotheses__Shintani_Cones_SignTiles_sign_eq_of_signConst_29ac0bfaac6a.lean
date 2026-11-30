-- Prove2me | Theorems.hex_73.hex_2b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_SignTiles_sign_eq_of_signConst_29ac0bfaac6a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_SignTiles_sign_eq_of_signConst_29ac0bfaac6a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:09:46.521994+00:00
-- url     : https://prove2.me/theorems/732b67c9-d796-5fa3-a768-6b1b74e0fbdd
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Sign Tiles sign eq of sign Const 29ac0bfaac6a: P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Sign Tiles sign eq of sign
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Sign Tiles sign eq of sign Const 29ac0bfaac6a construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Sign Tiles sign eq of sign Const 29ac0bfaac6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SimplicialConeTiling.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SimplicialConeTiling.lean#L47-L52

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_SignTiles_sign_eq_of_signConst_29ac0bfaac6a {l : V →ₗ[ℚ] ℚ} {A : Set V} (h : SignConst l A) {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    SignType.sign (l x) = SignType.sign (l y) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Cones».«SignTiles».«sign_eq_of_signConst» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_SignTiles_sign_eq_of_signConst_29ac0bfaac6a

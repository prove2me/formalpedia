-- Prove2me | Theorems.hex_8b.hex_32.Thm_GlobalTheory_AlmostEt_LevDer_kap_eq
-- name    : GlobalTheory.AlmostEt.LevDer.kap_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:30:50.283348+00:00
-- url     : https://prove2.me/theorems/8b3290e3-3d21-5e4c-8507-857e1ad92f65
-- title:
--   Lev Der: kap eq
-- statement:
--   The Lev Der construction uses the kap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationTowerLevelAlgebraPrescribed.lean#L157-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationTowerLevelAlgebraPrescribed.lean#L157-L179

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerEmbeddingInjectiveStatement
import Definitions.hex_7c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.LevDer
open Polynomial TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.AlmostEt.LevDer.kap_eq (T : Tower p Ω) (n : ℕ) (ι : On p n →ₐ[O0 p] Ω) (hι : IsEmb T n ι) (a : On p n) :
    (kap T n a : Ω) = ι a := by sorry

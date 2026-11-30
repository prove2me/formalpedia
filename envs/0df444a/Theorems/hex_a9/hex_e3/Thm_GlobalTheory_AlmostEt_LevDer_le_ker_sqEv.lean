-- Prove2me | Theorems.hex_a9.hex_e3.Thm_GlobalTheory_AlmostEt_LevDer_le_ker_sqEv
-- name    : GlobalTheory.AlmostEt.LevDer.le_ker_sqEv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:31:19.116301+00:00
-- url     : https://prove2.me/theorems/a9e3815d-c5d6-5363-b402-623871312a36
-- title:
--   Lev Der: le ker sq Ev
-- statement:
--   The Lev Der construction uses the le ker sq Ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationTowerLevelAlgebraPrescribed.lean#L182-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationTowerLevelAlgebraPrescribed.lean#L182-L194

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
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.AlmostEt.LevDer.le_ker_sqEv (T : Tower p Ω) (n : ℕ) {M : Type} [AddCommGroup M]
    [Module (integralClosure (O0 p) Ω) M] [Module (integralClosure (O0 p) Ω)ᵐᵒᵖ M]
    [IsCentralScalar (integralClosure (O0 p) Ω) M] (μ ν : M)
    (hμ : (Polynomial.aeval (zS T n) (Polynomial.derivative (Polynomial.cyclotomic (p ^ n) (O0 p)))) • μ = 0)
    (hν : ((p : (integralClosure (O0 p) Ω)) ^ n * qS T n ^ (p ^ n - 1)) • ν = 0) :
    towerIdeal p n ≤ RingHom.ker (sqEv (A := O0 p) (zS T n) (qS T n) μ ν) := by sorry

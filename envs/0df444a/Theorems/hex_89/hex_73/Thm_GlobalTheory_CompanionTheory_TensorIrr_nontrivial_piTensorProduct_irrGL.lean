-- Prove2me | Theorems.hex_89.hex_73.Thm_GlobalTheory_CompanionTheory_TensorIrr_nontrivial_piTensorProduct_irrGL
-- name    : GlobalTheory.CompanionTheory.TensorIrr.nontrivial_piTensorProduct_irrGL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:31:54.42157+00:00
-- url     : https://prove2.me/theorems/89733ba8-84f5-55d9-a071-64048c754e4c
-- title:
--   Tensor Irr: nontrivial pi Tensor Product irr GL
-- statement:
--   The Tensor Irr construction uses the nontrivial pi Tensor Product irr GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PiTensorIrreducibleNontrivial.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PiTensorIrreducibleNontrivial.lean#L33-L37

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_95.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiTensorIrreducibleNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensorIrr

theorem GlobalTheory.CompanionTheory.TensorIrr.nontrivial_piTensorProduct_irrGL : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ {h : ℕ} (x : Fin h → IrrGL k), Nontrivial (PiTensorProduct ℂ (fun a => (x a).2.rep.V)) := by sorry

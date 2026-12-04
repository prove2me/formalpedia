-- Prove2me | Theorems.hex_a9.hex_b9.Thm_PositivityTheory_Lit1_SegRep_PIrr_isIrreducible_piTensor_segTerm
-- name    : PositivityTheory.Lit1.SegRep.PIrr.isIrreducible_piTensor_segTerm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:35:43.092561+00:00
-- url     : https://prove2.me/theorems/a9b9edcb-d47b-529b-9053-30adc5dfbc6e
-- title:
--   PIrr: is Irreducible pi Tensor seg Term
-- statement:
--   The PIrr construction uses the is Irreducible pi Tensor seg Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SegmentRepresentations/IsIrreduciblePiTensorSegTerm.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SegmentRepresentations/IsIrreduciblePiTensorSegTerm.lean#L11-L19

import Mathlib
import Definitions.hex_9a.hex_51.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SegmentRepresentations_SegmentRepresentationLit
import Definitions.hex_90.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPosOfSocle
import Definitions.hex_53.hex_5d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SegmentRepresentations_IsIrreduciblePiTensorSegTerm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.Published
open PositivityTheory PositivityTheory.Lit1 PositivityTheory.Lit1.SegRep PositivityTheory.Lit1.SegRep.PIrr

theorem PositivityTheory.Lit1.SegRep.PIrr.isIrreducible_piTensor_segTerm {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {d : ℕ} (σ : IrrRep (GL (Fin d) k)) (l : ℕ) :
    (piTensor (segTerm σ.ρ l)).IsIrreducible := by sorry

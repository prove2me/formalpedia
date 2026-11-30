-- Prove2me | Theorems.hex_be.hex_1a.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_det_conj_val
-- name    : PositivityTheory.PfBern.cocyclesToWachVectorsExponent.det_conj_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:50:47.320286+00:00
-- url     : https://prove2.me/theorems/be1aac24-325c-5115-bbad-d3e8ca46f5ea
-- title:
--   cocycles To Wach Vectors Exponent: det conj val
-- statement:
--   The cocycles To Wach Vectors Exponent construction uses the det conj val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L275-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L275-L278

import Mathlib
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter ValuativeRel GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.GelfandKazhdan PositivityTheory.PfBern.ThmA
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.cocyclesToWachVectorsExponent
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.PfBern.cocyclesToWachVectorsExponent.det_conj_val {m : ℕ} (h x : GL (Fin m) k) :
    ((h : Matrix (Fin m) (Fin m) k) * (x : Matrix (Fin m) (Fin m) k) *
      ((h⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k)).det = (x : Matrix (Fin m) (Fin m) k).det := by sorry

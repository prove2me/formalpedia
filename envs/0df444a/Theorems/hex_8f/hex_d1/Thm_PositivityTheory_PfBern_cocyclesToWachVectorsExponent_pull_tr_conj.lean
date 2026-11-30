-- Prove2me | Theorems.hex_8f.hex_d1.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_pull_tr_conj
-- name    : PositivityTheory.PfBern.cocyclesToWachVectorsExponent.pull_tr_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:50:49.078655+00:00
-- url     : https://prove2.me/theorems/8fd1ecac-421c-55a0-bfa2-07f46d241d1b
-- title:
--   cocycles To Wach Vectors Exponent: pull tr conj
-- statement:
--   The cocycles To Wach Vectors Exponent construction uses the pull tr conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L222-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L222-L227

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

theorem PositivityTheory.PfBern.cocyclesToWachVectorsExponent.pull_tr_conj {m : ℕ} (g : GL (Fin m) k) (φ : SB (GL (Fin m) k)) :
    pull trHomeo (pull (conjHomeo g) φ) = pull (conjHomeo (trGL g)⁻¹) (pull trHomeo φ) := by sorry

-- Prove2me | Theorems.hex_76.hex_bf.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_extZ_val
-- name    : PositivityTheory.PfBern.cocyclesToWachVectorsExponent.extZ_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:49:41.145838+00:00
-- url     : https://prove2.me/theorems/76bf587e-2e3b-5fd0-b4e4-716b537db0f0
-- title:
--   cocycles To Wach Vectors Exponent: ext Z val
-- statement:
--   The cocycles To Wach Vectors Exponent construction uses the ext Z val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L66-L67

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
variable {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalDivisionRing k] {m : ℕ}
variable [T2Space k]

theorem PositivityTheory.PfBern.cocyclesToWachVectorsExponent.extZ_val (φ : SB (GL (Fin m) k)) (u : GL (Fin m) k) : extZ φ u.val = φ.1 u := by sorry

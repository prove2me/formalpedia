-- Prove2me | Theorems.hex_da.hex_e8.Thm_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_trGL_glEmb
-- name    : PositivityTheory.PfBern.cocyclesToWachVectorsExponent.trGL_glEmb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:50:55.18706+00:00
-- url     : https://prove2.me/theorems/dae89bc8-7bc1-53d0-852b-582da35d513f
-- title:
--   cocycles To Wach Vectors Exponent: tr GL gl Emb
-- statement:
--   The cocycles To Wach Vectors Exponent construction uses the tr GL gl Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L14-L20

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
variable {k : Type} [Field k]

theorem PositivityTheory.PfBern.cocyclesToWachVectorsExponent.trGL_glEmb (n : ℕ) (g : GL (Fin n) k) : trGL (glEmb k n g) = glEmb k n (trGL g) := by sorry

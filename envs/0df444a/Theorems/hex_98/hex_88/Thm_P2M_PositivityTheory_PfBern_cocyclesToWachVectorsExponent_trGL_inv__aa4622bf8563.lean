-- Prove2me | Theorems.hex_98.hex_88.Thm_P2M_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_trGL_inv__aa4622bf8563
-- name    : P2M_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_trGL_inv__aa4622bf8563
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:50:51.616958+00:00
-- url     : https://prove2.me/theorems/98886853-5963-5c52-aaf7-2d6fe12916e5
-- title:
--   P2 M Positivity Theory Pf Bern cocycles To Wach Vectors Exponent tr GL inv  aa4622bf8563: P2 M Positivity Theory Pf Bern cocycles To Wach Vectors Exponent tr GL inv  aa4622bf8563
-- statement:
--   The P2 M Positivity Theory Pf Bern cocycles To Wach Vectors Exponent tr GL inv  aa4622bf8563 construction uses the P2 M Positivity Theory Pf Bern cocycles To Wach Vectors Exponent tr GL inv  aa4622bf8563 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/LeviTransposeDistributions/BoundOneTwo.lean#L22-L24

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

theorem P2M_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_trGL_inv__aa4622bf8563 {m : ℕ} (g : GL (Fin m) k) : trGL g⁻¹ = (trGL g)⁻¹ := by sorry

alias «PositivityTheory».«PfBern».«cocyclesToWachVectorsExponent».«trGL_inv'» := P2M_PositivityTheory_PfBern_cocyclesToWachVectorsExponent_trGL_inv__aa4622bf8563

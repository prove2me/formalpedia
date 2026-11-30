-- Prove2me | Theorems.hex_a1.hex_93.Thm_GlobalTheory_CompanionTheory_RgEisLeft_bGood
-- name    : GlobalTheory.CompanionTheory.RgEisLeft.bGood
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:01:54.188194+00:00
-- url     : https://prove2.me/theorems/a193e783-5dbb-54ff-b5e1-87ed4b6c12ea
-- title:
--   Rg Eis Left: b Good
-- statement:
--   The Rg Eis Left construction uses the b Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundaryTermGood.lean#L199-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundaryTermGood.lean#L199-L220

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_8e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundaryTermGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Metric PositivityTheory.RgEis PositivityTheory.RgEis.MG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisLeft

theorem GlobalTheory.CompanionTheory.RgEisLeft.bGood : BGood := by sorry

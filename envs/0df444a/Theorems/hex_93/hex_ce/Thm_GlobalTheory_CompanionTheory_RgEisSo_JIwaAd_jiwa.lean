-- Prove2me | Theorems.hex_93.hex_ce.Thm_GlobalTheory_CompanionTheory_RgEisSo_JIwaAd_jiwa
-- name    : GlobalTheory.CompanionTheory.RgEisSo.JIwaAd.jiwa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:05:10.626107+00:00
-- url     : https://prove2.me/theorems/93ce5fc1-94c4-5677-8e60-5ea90bf5fb32
-- title:
--   JIwa Ad: jiwa
-- statement:
--   The JIwa Ad construction uses the jiwa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapMemKGL.lean#L126-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapMemKGL.lean#L126-L180

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_5f.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapMemKGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisSo GlobalTheory.CompanionTheory.RgEisSo.JIwaAd
open GroundTheory.Global
variable {F E R : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [CommRing R] [TopologicalSpace R]

theorem GlobalTheory.CompanionTheory.RgEisSo.JIwaAd.jiwa : StdGood → JIwa := by sorry

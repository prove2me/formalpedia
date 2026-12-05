-- Prove2me | Theorems.hex_d4.hex_11.Thm_GlobalTheory_CompanionTheory_RgEisSo_JIwaAd_dg_mul
-- name    : GlobalTheory.CompanionTheory.RgEisSo.JIwaAd.dg_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:04:39.640653+00:00
-- url     : https://prove2.me/theorems/d411e9a7-bb14-5130-8b1a-89a499f0339b
-- title:
--   JIwa Ad: dg mul
-- statement:
--   The JIwa Ad construction uses the dg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapMemKGL.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapMemKGL.lean#L37-L43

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
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RgEisSo.JIwaAd.dg_mul (x y : Rˣ) : dg ι (x * y) = dg ι x * dg ι y := by sorry

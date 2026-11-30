-- Prove2me | Theorems.hex_c5.hex_ad.Thm_GlobalTheory_CompanionTheory_EisMG_zetaOne_of_epMain
-- name    : GlobalTheory.CompanionTheory.EisMG.zetaOne_of_epMain
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:03:08.600728+00:00
-- url     : https://prove2.me/theorems/c5ad34e9-5cd1-5417-bed3-47c6eb54fe97
-- title:
--   Eis MG: zeta One of ep Main
-- statement:
--   The Eis MG construction uses the zeta One of ep Main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaValueAtOne.lean#L51-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaValueAtOne.lean#L51-L65

import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_37.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaValueAtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisMG
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
variable {k : Type} [Field k] [NumberField k]

theorem GlobalTheory.CompanionTheory.EisMG.zetaOne_of_epMain : EpMain → ZetaOne := by sorry

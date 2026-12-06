-- Prove2me | Theorems.hex_b3.hex_ce.Thm_GlobalTheory_CompanionTheory_EisJMir_jmir
-- name    : GlobalTheory.CompanionTheory.EisJMir.jmir
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:58:46.670993+00:00
-- url     : https://prove2.me/theorems/b3ce94bc-e8b6-5579-9dbd-81baeebe4b48
-- title:
--   Eis JMir: jmir
-- statement:
--   The Eis JMir construction uses the jmir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsHtHalfSub.lean#L68-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsHtHalfSub.lean#L68-L207

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_04.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHtHalfSub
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
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisJMir

theorem GlobalTheory.CompanionTheory.EisJMir.jmir : StdGood → GrpTop → BdetLaw → ExtLaw → ParLaw → JTop → JCpt → JPar → JIwa → JRat → JCh → JMir := by sorry

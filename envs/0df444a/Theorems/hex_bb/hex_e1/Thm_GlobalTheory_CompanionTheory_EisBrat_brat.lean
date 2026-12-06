-- Prove2me | Theorems.hex_bb.hex_e1.Thm_GlobalTheory_CompanionTheory_EisBrat_brat
-- name    : GlobalTheory.CompanionTheory.EisBrat.brat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T18:53:15.24469+00:00
-- url     : https://prove2.me/theorems/bbe1a893-c008-5085-8602-ff5428d64125
-- title:
--   Eis Brat: brat
-- statement:
--   The Eis Brat construction uses the brat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Brat.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Brat.lean#L11-L25

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_42.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Brat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisBrat
open scoped TensorProduct NumberField.AdeleRing
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl

theorem GlobalTheory.CompanionTheory.EisBrat.brat : BRat := by sorry

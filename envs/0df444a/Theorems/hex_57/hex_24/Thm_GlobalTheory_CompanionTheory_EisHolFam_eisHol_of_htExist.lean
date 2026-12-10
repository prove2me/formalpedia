-- Prove2me | Theorems.hex_57.hex_24.Thm_GlobalTheory_CompanionTheory_EisHolFam_eisHol_of_htExist
-- name    : GlobalTheory.CompanionTheory.EisHolFam.eisHol_of_htExist
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T08:41:42.150364+00:00
-- url     : https://prove2.me/theorems/5724f123-01d0-559f-b218-9beeb3e6f91d
-- title:
--   Eis Hol Fam: eis Hol of ht Exist
-- statement:
--   The Eis Hol Fam construction uses the eis Hol of ht Exist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinHolomorphyOfHeights.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinHolomorphyOfHeights.lean#L18-L33

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_04.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinConvergent
import Definitions.hex_ba.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHolomorphyOfHeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal Matrix NNReal
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory GlobalTheory.SiegelFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.AdelicU GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn
open PositivityTheory.Rg.Rsw
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisHolFam
open GlobalTheory.StdUnn.HeightExists GlobalTheory.StdUnn.PolesModel

theorem GlobalTheory.CompanionTheory.EisHolFam.eisHol_of_htExist : HtExist → EisHol := by sorry

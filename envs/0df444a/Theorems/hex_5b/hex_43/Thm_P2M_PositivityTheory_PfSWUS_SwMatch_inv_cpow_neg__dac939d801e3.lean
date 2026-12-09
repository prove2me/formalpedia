-- Prove2me | Theorems.hex_5b.hex_43.Thm_P2M_PositivityTheory_PfSWUS_SwMatch_inv_cpow_neg__dac939d801e3
-- name    : P2M_PositivityTheory_PfSWUS_SwMatch_inv_cpow_neg__dac939d801e3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:54:22.866619+00:00
-- url     : https://prove2.me/theorems/5b43306e-a3d5-545c-ab32-adcba18a023f
-- title:
--   P2 M Positivity Theory Pf SWUS Sw Match inv cpow neg  dac939d801e3: P2 M Positivity Theory Pf SWUS Sw Match inv cpow neg  dac939d801e3
-- statement:
--   The P2 M Positivity Theory Pf SWUS Sw Match inv cpow neg  dac939d801e3 construction uses the P2 M Positivity Theory Pf SWUS Sw Match inv cpow neg  dac939d801e3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/SchrodingerMatching/ConjHConjHInv.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/SchrodingerMatching/ConjHConjHInv.lean#L30-L38

import Definitions.hex_37.hex_ae.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SchrodingerMatching_HaarFam
import Definitions.hex_2b.hex_3c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SchrodingerMatching_ConjHConjHInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.SwMatch
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd GlobalTheory.CompanionTheory.SiegelND
variable {D : D7} {n : ℕ}

theorem P2M_PositivityTheory_PfSWUS_SwMatch_inv_cpow_neg__dac939d801e3 (x : ℝ≥0) {w : ℂ} (hw : w ≠ 0) : (((x : ℝ)⁻¹ : ℝ) : ℂ) ^ (-w) = npow x w := by sorry

alias «PositivityTheory».«PfSWUS».«SwMatch».«inv_cpow_neg'» := P2M_PositivityTheory_PfSWUS_SwMatch_inv_cpow_neg__dac939d801e3

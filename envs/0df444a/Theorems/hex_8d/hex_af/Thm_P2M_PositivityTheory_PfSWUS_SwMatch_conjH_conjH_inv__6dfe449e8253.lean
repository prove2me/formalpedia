-- Prove2me | Theorems.hex_8d.hex_af.Thm_P2M_PositivityTheory_PfSWUS_SwMatch_conjH_conjH_inv__6dfe449e8253
-- name    : P2M_PositivityTheory_PfSWUS_SwMatch_conjH_conjH_inv__6dfe449e8253
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:53:42.383709+00:00
-- url     : https://prove2.me/theorems/8daf0efc-a7f0-5b85-88a9-13374ba8bea1
-- title:
--   P2 M Positivity Theory Pf SWUS Sw Match conj H conj H inv  6dfe449e8253: P2 M Positivity Theory Pf SWUS Sw Match conj H conj H inv  6dfe449e8253
-- statement:
--   The P2 M Positivity Theory Pf SWUS Sw Match conj H conj H inv  6dfe449e8253 construction uses the P2 M Positivity Theory Pf SWUS Sw Match conj H conj H inv  6dfe449e8253 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/SchrodingerMatching/ConjHConjHInv.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/SchrodingerMatching/ConjHConjHInv.lean#L18-L28

import Definitions.hex_37.hex_ae.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SchrodingerMatching_HaarFam
import Definitions.hex_2b.hex_3c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SchrodingerMatching_ConjHConjHInv
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem P2M_PositivityTheory_PfSWUS_SwMatch_conjH_conjH_inv__6dfe449e8253 (a : GL (Fin n) (AE D)) (b : hermA D n) : conjH a (conjH a⁻¹ b) = b := by sorry

alias «PositivityTheory».«PfSWUS».«SwMatch».«conjH_conjH_inv'» := P2M_PositivityTheory_PfSWUS_SwMatch_conjH_conjH_inv__6dfe449e8253

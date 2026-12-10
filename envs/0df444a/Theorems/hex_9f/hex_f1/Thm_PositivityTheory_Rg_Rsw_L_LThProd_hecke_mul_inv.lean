-- Prove2me | Theorems.hex_9f.hex_f1.Thm_PositivityTheory_Rg_Rsw_L_LThProd_hecke_mul_inv
-- name    : PositivityTheory.Rg.Rsw.L.LThProd.hecke_mul_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T09:25:15.835885+00:00
-- url     : https://prove2.me/theorems/9ff11d92-c281-5234-a6b4-3d90a6cea878
-- title:
--   LTh Prod: hecke mul inv
-- statement:
--   The LTh Prod construction uses the hecke mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LThProdA.lean#L67-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LThProdA.lean#L67-L76

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_16.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankOneThetaTotal
import Definitions.hex_9d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductThetaOfSchwartzTensor
import Definitions.hex_c6.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductMeasureStatement
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzTensorDensity
import Definitions.hex_03.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCharacterEtaCondition
import Definitions.hex_d2.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LThProdA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.OneRow
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LThProd
variable {D : D7}

theorem PositivityTheory.Rg.Rsw.L.LThProd.hecke_mul_inv {χ ε : (AE D)ˣ →* Circle} (hχ : IsHeckeChar D χ) (hε : IsHeckeChar D ε) :
    IsHeckeChar D (χ * ε⁻¹) := by sorry

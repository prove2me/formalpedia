-- Prove2me | Theorems.hex_60.hex_82.Thm_GlobalTheory_ResLoc_resTied_withLoc
-- name    : GlobalTheory.ResLoc.resTied_withLoc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:56:01.559033+00:00
-- url     : https://prove2.me/theorems/6082f116-989f-5739-8b11-284829d4a5ed
-- title:
--   Res Loc: res Tied with Loc
-- statement:
--   The Res Loc construction uses the res Tied with Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualCompatibleRows.lean#L147-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualCompatibleRows.lean#L147-L154

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_bb.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolyEqOfIsRowPar
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
import Definitions.hex_1e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IotaOQContinuousInjective
import Definitions.hex_ee.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalStrongMultiplicityOneOfAnalytic
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChebSplitNd
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAboveL
import Definitions.hex_35.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsXdAllIff
import Definitions.hex_6f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfIota
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PairsOfTransport
import Definitions.hex_d0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalParameterLawsOfWeilDeligneIdentification
import Definitions.hex_18.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIrreducibleTwist
import Definitions.hex_82.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitPlaceEq
import Definitions.hex_02.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TieAutAndSplit
import Definitions.hex_25.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairReadingOfJoinStatement
import Definitions.hex_fc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrueReadingWithLawsStatement
import Definitions.hex_55.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyJoinOfAgreementStatement
import Definitions.hex_6f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Adm2OfPublishedInputsStatement
import Definitions.hex_35.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeStandardTwistStatement
import Definitions.hex_cf.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTiedRealizationPlaceStatement
import Definitions.hex_8e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceLocalIndexStatement
import Definitions.hex_fd.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceWeightPositiveStatement
import Definitions.hex_23.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualCompatibleRows
import Theorems.hex_8a.hex_06.Thm_Formalism_FourierDecayAlt_P_A6x7_big
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cd.hex_80.Thm_GlobalTheory_EigTie_resTied_of_plSide
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_PartDims_places
import Theorems.hex_04.hex_4c.Thm_GlobalTheory_RepsObj_row
import Theorems.hex_f1.hex_a7.Thm_GlobalTheory_ZH_ClosLift_big
import Theorems.hex_6c.hex_98.Thm_GlobalTheory_ZH_TestMap_big
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_ZH_TorsCrd_big
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResLoc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory.EigTie (ResTied IsRowPar plRed resTied_of_plSide)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE OnW)
set_option maxHeartbeats 1000000

theorem GlobalTheory.ResLoc.resTied_withLoc (D : D7) (cf : CharFrame D) (jE : D.host.E →+* Qb) (A : SideA D cf jE) (M : MtFam D) (C : NChoice D)
    (tup : D.what₂.Tup → Fin D.R.m → HChar D.host.E) (big : D.what₂.places.Pl → Finset ℂ) (L : LocAll (lay0 D))
    (Sp : NdSpec A.pl M C big L.X L.T) (Au : AutSpec A M tup Sp.iq L.Y L.C) (hC : GlobalTheory.RowTie.ChebSplit D.nd)
    (hlam : GlobalTheory.NRows.LamUsed D) (hrep : GlobalTheory.RowTie.RowRepAtG (withLoc L)) (Rw : RowSide (withLoc L))
    (hRw : ∀ σ w, Rw.locR σ w = A.row.locR σ w) : ResTied (withLoc L) Rw := by sorry

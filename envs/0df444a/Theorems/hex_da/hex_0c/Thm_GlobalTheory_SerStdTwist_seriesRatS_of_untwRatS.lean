-- Prove2me | Theorems.hex_da.hex_0c.Thm_GlobalTheory_SerStdTwist_seriesRatS_of_untwRatS
-- name    : GlobalTheory.SerStdTwist.seriesRatS_of_untwRatS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:32:16.745968+00:00
-- url     : https://prove2.me/theorems/da0c2316-979c-5842-80f3-98f8948c67c0
-- title:
--   Ser Std Twist: series Rat S of untw Rat S
-- statement:
--   The Ser Std Twist construction uses the series Rat S of untw Rat S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaSeriesRationalOnGoodCoversOfUntwisted.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaSeriesRationalOnGoodCoversOfUntwisted.lean#L18-L32

import Mathlib
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalFormsDetTwistMulRationalStatement
import Definitions.hex_00.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaWeilTwist
import Definitions.hex_ad.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaSeriesRationalOnGoodCoversOfUntwisted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels GlobalTheory.SerRatRay
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SerStdTwist

theorem GlobalTheory.SerStdTwist.seriesRatS_of_untwRatS (hRF : GlobalTheory.Published.RayClassFieldSt) (hU : GlobalTheory.SerStd.UntwRatS) : GlobalTheory.SerStd.SeriesRatS := by sorry

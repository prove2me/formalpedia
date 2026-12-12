-- Prove2me | Theorems.hex_aa.hex_cb.Thm_GlobalTheory_DetOmPull_alg_dualMapR
-- name    : GlobalTheory.DetOmPull.alg_dualMapR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:04:51.17548+00:00
-- url     : https://prove2.me/theorems/aacbde5f-1df9-5f62-80a6-a92374b6846c
-- title:
--   Det Om Pull: alg dual Map R
-- statement:
--   The Det Om Pull construction uses the alg dual Map R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetOmPullbackIso.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetOmPullbackIso.lean#L30-L37

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_2b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartLieBasisMatrices
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_de.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SectionsRestrictAlongBaseChangeStatement
import Definitions.hex_74.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetOmPullbackIso
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.DetOmPull
open GlobalTheory.FlagMod GlobalTheory.Reg

theorem GlobalTheory.DetOmPull.alg_dualMapR {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    spMap (ReciprocityTheory.ChartRestriction.G.Chart.dualMapR f) ≫ spMap (algebraMap A (DualNumber A)) =
      spMap (algebraMap B (DualNumber B)) ≫ spMap f := by sorry

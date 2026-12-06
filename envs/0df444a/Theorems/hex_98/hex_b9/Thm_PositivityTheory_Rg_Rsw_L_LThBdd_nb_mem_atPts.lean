-- Prove2me | Theorems.hex_98.hex_b9.Thm_PositivityTheory_Rg_Rsw_L_LThBdd_nb_mem_atPts
-- name    : PositivityTheory.Rg.Rsw.L.LThBdd.nb_mem_atPts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:55:38.998048+00:00
-- url     : https://prove2.me/theorems/98b9cc7f-2abf-5479-9313-efe0222f7c9e
-- title:
--   LTh Bdd: nb mem at Pts
-- statement:
--   The LTh Bdd construction uses the nb mem at Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LThBddB.lean#L53-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LThBddB.lean#L53-L65

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_16.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AdelicConjTransposeBlockMatrixTwoByTwoFin_a0f6f0cb8c23f92f
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_42.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LThBddB
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LThBdd
variable {D : D7} {n : ℕ}

theorem PositivityTheory.Rg.Rsw.L.LThBdd.nb_mem_atPts {nb : hermA D n → G D n} (hnb : IsNMap nb) {v : Pl D} (x : hermA D n)
    (hinf : ∀ w i j, compInf D.host.F D.host.E w (x.1 i j) = 0) (hoff : ∀ v' ≠ v, ∀ i j, cv D v' (x.1 i j) = 0) :
    nb x ∈ atPts D.sp.cm.sig (Jst D n) {v} := by sorry

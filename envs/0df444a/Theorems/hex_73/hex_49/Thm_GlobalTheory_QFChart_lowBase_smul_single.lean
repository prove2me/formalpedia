-- Prove2me | Theorems.hex_73.hex_49.Thm_GlobalTheory_QFChart_lowBase_smul_single
-- name    : GlobalTheory.QFChart.lowBase_smul_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:20:55.968807+00:00
-- url     : https://prove2.me/theorems/7349c16d-1ad9-52f2-bce0-bdd6e2e23277
-- title:
--   QFChart: low Base smul single
-- statement:
--   The QFChart construction uses the low Base smul single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiFiniteTautologicalChartOfSeparation.lean#L378-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiFiniteTautologicalChartOfSeparation.lean#L378-L389

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_45.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGensOfDataFrom
import Definitions.hex_ed.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsNoetherianRingCompletedStalkSiegelFibrePower
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerFactor
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_2b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldMapFiniteOfQuasiFinite
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
import Definitions.hex_07.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfGenericAbelianOfClosedIsGt
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiFiniteTautologicalChartOfSeparation
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_2c.hex_1e.Thm_GlobalTheory_Toroidal_IsMonomial_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.QFChart
open GlobalTheory.SiegJoin GlobalTheory.Poinc GlobalTheory.TChart
variable {o : Type} [CommRing o] {ζ : o} {g n : ℕ} {φ : InvFun ℤ}

theorem GlobalTheory.QFChart.lowBase_smul_single (B : LowBase ζ n) (k : ℕ) (i : Fin B.T.r) :
    (B.T.c₀ ((k : ℤ) • Pi.single i 1)).left ≫ B.β = B.u ≫ (LowChart.coord B.F i).left ≫ (𝟙 B.F.univ.A ^ k).left := by sorry

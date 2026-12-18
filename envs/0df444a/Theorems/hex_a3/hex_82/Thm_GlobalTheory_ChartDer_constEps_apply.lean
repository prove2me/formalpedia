-- Prove2me | Theorems.hex_a3.hex_82.Thm_GlobalTheory_ChartDer_constEps_apply
-- name    : GlobalTheory.ChartDer.constEps_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T07:01:15.322476+00:00
-- url     : https://prove2.me/theorems/a3828e52-e6c5-5ad7-84c2-24a5e9948f48
-- title:
--   Chart Der: const Eps apply
-- statement:
--   The Chart Der construction uses the const Eps apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogKodairaSpencerInjectiveModMaximalBoundary.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogKodairaSpencerInjectiveModMaximalBoundary.lean#L37-L40

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_4c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLePreimageOfClosedPoint
import Definitions.hex_30.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedBoundaryPointMaximalIdealStatement
import Definitions.hex_e0.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationConstantOfLogKodairaSpencerMemStatement
import Definitions.hex_60.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogVectorFieldMemMaxIdealSmulOfVanishingStatement
import Definitions.hex_5b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDerivationExtendsCompletedToricChartRing
import Definitions.hex_83.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DirEqZeroOfConst
import Definitions.hex_6f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogKodairaSpencerInjectiveModMaximalBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LocM GlobalTheory.PolFan ReciprocityTheory.AnForm.R
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChartDer

theorem GlobalTheory.ChartDer.constEps_apply {σ k : Type} [Field k] (δ : Derivation ℤ (MvPowerSeries σ k) (MvPowerSeries σ k))
    (r : MvPowerSeries σ k) :
    constEps δ r = TrivSqZeroExt.inl (MvPowerSeries.constantCoeff r) +
      TrivSqZeroExt.inr (MvPowerSeries.constantCoeff (δ r)) := by sorry

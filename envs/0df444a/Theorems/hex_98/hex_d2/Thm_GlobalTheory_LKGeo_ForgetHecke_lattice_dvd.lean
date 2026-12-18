-- Prove2me | Theorems.hex_98.hex_d2.Thm_GlobalTheory_LKGeo_ForgetHecke_lattice_dvd
-- name    : GlobalTheory.LKGeo.ForgetHecke.lattice_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T07:24:20.978485+00:00
-- url     : https://prove2.me/theorems/98d2dd31-c2da-5ca7-b034-8237cbcab709
-- title:
--   Forget Hecke: lattice dvd
-- statement:
--   The Forget Hecke construction uses the lattice dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ForgetIsHeckeOne.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ForgetIsHeckeOne.lean#L25-L27

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_b7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
import Definitions.hex_55.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLevelForgettingFiniteEtaleSurjective
import Definitions.hex_90.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyOfFinitePresentationOfIsQProjOver
import Definitions.hex_c0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtModelForgetFiniteEtale
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_30.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidLevelRigid
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromPStatement
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmulStatement
import Definitions.hex_81.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForgetIsHeckeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LKGeo GlobalTheory.LKGeo.ForgetHecke
variable {p : ℕ} [Fact p.Prime] {D : Datum p}

theorem GlobalTheory.LKGeo.ForgetHecke.lattice_dvd (n : ℕ) (hn : 0 < n) (hp : n.Coprime p) (z : D.La)
    (h : ∃ w ∈ LaHat D, inAf D z = n • w) : ∃ u : D.La, z = n • u := by sorry

-- Prove2me | Theorems.hex_b1.hex_65.Thm_GlobalTheory_ConstPointCone_dir_eq_zero_of_const
-- name    : GlobalTheory.ConstPointCone.dir_eq_zero_of_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:27:28.092135+00:00
-- url     : https://prove2.me/theorems/b165263b-664e-5a9f-9bcc-3feb68bf58ea
-- title:
--   Const Point Cone: dir eq zero of const
-- statement:
--   The Const Point Cone construction uses the dir eq zero of const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DirEqZeroOfConst.lean#L26-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DirEqZeroOfConst.lean#L26-L67

import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndRelDimOfIsGrpPullback
import Definitions.hex_fa.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupPullbackAbelianSchemeDualNumberEqStatement
import Definitions.hex_be.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PulledBackLineBundleAutomorphismEqConstStatement
import Definitions.hex_bb.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberUnitEqOfGermEqStatement
import Definitions.hex_8e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinIndepIntBilinFormCharZeroCombinationEqZeroStatement
import Definitions.hex_b3.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialBoundaryFamilyParamNeZeroStatement
import Definitions.hex_49.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitPartOfPeriodTauMonomialStatement
import Definitions.hex_83.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DirEqZeroOfConst
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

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
open GlobalTheory GlobalTheory.ConstPointCone

theorem GlobalTheory.ConstPointCone.dir_eq_zero_of_const : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (Q : DegPre R) (m : ℕ) (t : Fin m → R) (gam : Fin m → LinearMap.BilinForm ℤ Q.X), IsMonomial Q t gam → LinearIndependent ℤ gam → (∀ i, t i ∈ maximalIdeal R) → (∀ i y z, gam i y z = gam i z y) → ∀ (k : Type) [Field k] [CharZero k] (ρ : R →+* DualNumber k) (a : Fin m → k), (∀ r, (ρ r).snd = 0) → IsConstAlong Q t gam ρ a → a = 0 := by sorry

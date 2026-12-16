-- Prove2me | Theorems.hex_57.hex_bc.Thm_GlobalTheory_PtExt_cobOne_algebraMap
-- name    : GlobalTheory.PtExt.cobOne_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:55:07.694896+00:00
-- url     : https://prove2.me/theorems/57bc17d8-4146-58f9-8463-3f06b3f12d64
-- title:
--   Pt Ext: cob One algebra Map
-- statement:
--   The Pt Ext construction uses the cob One algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalRigidifiedExtensionOfDeRhamClassUnique.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalRigidifiedExtensionOfDeRhamClassUnique.lean#L27-L30

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_c2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleTensorLiftApplyEqTwoPointValueStatement
import Definitions.hex_5d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NaturalPointwiseCochainConstOfGlobalSectionsBaseStatement
import Definitions.hex_ef.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCocycleCotangentValueSubOfCoboundaryAStatement
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_09.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalRigidifiedExtensionOfDeRhamClassUnique
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PtExt

theorem GlobalTheory.PtExt.cobOne_algebraMap {R : Type} [CommRing R] {D : Type} [CommRing D] [Bialgebra R D] (r : R) :
    cobOne R D (algebraMap R D r) = -algebraMap R (D ⊗[R] D) r := by sorry

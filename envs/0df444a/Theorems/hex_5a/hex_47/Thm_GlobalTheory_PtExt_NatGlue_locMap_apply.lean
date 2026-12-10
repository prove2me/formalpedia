-- Prove2me | Theorems.hex_5a.hex_47.Thm_GlobalTheory_PtExt_NatGlue_locMap_apply
-- name    : GlobalTheory.PtExt.NatGlue.locMap_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:53:57.804372+00:00
-- url     : https://prove2.me/theorems/5a47c363-1323-5e0d-b219-73b5e672225d
-- title:
--   Nat Glue: loc Map apply
-- statement:
--   The Nat Glue construction uses the loc Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueElemOfNaturalFamilyOpenCoverPoints.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueElemOfNaturalFamilyOpenCoverPoints.lean#L18-L18

import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_4e.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueElemOfNaturalFamilyOpenCoverPoints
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PtExt GlobalTheory.PtExt.NatGlue
variable (R : Type) [CommRing R] {D : Type} [CommRing D] [Algebra R D]

theorem GlobalTheory.PtExt.NatGlue.locMap_apply (s x : D) : locMap R s x = algebraMap D (Localization.Away s) x := by sorry

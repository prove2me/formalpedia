-- Prove2me | Theorems.hex_86.hex_c1.Thm_GlobalTheory_HermTensorKernel_locZero_base
-- name    : GlobalTheory.HermTensorKernel.locZero_base
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:37:47.113939+00:00
-- url     : https://prove2.me/theorems/86c1b4d9-c65e-4a9d-aebe-6bd6ec90f61a
-- title:
--   Herm Tensor Kernel: loc Zero base
-- statement:
--   The Herm Tensor Kernel construction uses the loc Zero base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/KTrivOfUnimodular.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/KTrivOfUnimodular.lean#L39-L45

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivExternalTensorPowerLineBundle
import Definitions.hex_17.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
open GlobalTheory GlobalTheory.HermTensorKernel
open GlobalTheory.CechPic
variable {Y Y' B : Scheme.{0}}

theorem GlobalTheory.HermTensorKernel.locZero_base (π : Y ⟶ B) (d : Pic B) : LocZero π (pull π d) := by sorry

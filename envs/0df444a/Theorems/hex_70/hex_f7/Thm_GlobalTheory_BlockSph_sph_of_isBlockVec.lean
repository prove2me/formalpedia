-- Prove2me | Theorems.hex_70.hex_f7.Thm_GlobalTheory_BlockSph_sph_of_isBlockVec
-- name    : GlobalTheory.BlockSph.sph_of_isBlockVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:13:16.164333+00:00
-- url     : https://prove2.me/theorems/70f78b11-e231-5e6f-a627-954faabe77de
-- title:
--   Block Sph: sph of is Block Vec
-- statement:
--   The Block Sph construction uses the sph of is Block Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SphericalTwistOfBlockTypeVector.lean#L22-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SphericalTwistOfBlockTypeVector.lean#L22-L69

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_92.hex_89.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__UnlinkedProductIrreducible_fff344d9bb1525d2
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_e4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JacquetModuleImageNeZeroOfBlockTypeVectorStatement
import Definitions.hex_95.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientCommonEigenvectorStatement
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LeviRepParabolicCharStatement
import Definitions.hex_9b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLeviBlockEigenvectorAtIdentityStatement
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InSupportMulUnramifiedCharOfIntegralEigenvectorStatement
import Definitions.hex_31.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharInCuspidalSupportOfJacquetSubquotientFactorStatement
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalTwistOfJacquetConstituentEmptyBlockStatement
import Definitions.hex_fb.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalTwistOfBlockTypeVector
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
open GlobalTheory GlobalTheory.BlockSph

theorem GlobalTheory.BlockSph.sph_of_isBlockVec : GlobalTheory.Published.BernsteinZelevinskyFiniteness → GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.DepthZeroJacquetInjective → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (χ : kˣ →* ℂˣ) (π : Irr k (r + t)) (π₁ : Irr k r) (π₂ : Irr k t) (v : π.V), IsSmoothChar χ → IsTame χ → (∀ α : ℂˣ, ¬ InSupport π₁.π (χ * unrChar k α)) → Nonempty (π.π.Equiv (prod₂ π₁.π π₂.π)) → v ≠ 0 → IsBlockVec χ π.π v → IsSpherical (twist π₂.π (detChar (Fin t) χ⁻¹)) := by sorry

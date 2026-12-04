-- Prove2me | Theorems.hex_68.hex_f9.Thm_GlobalTheory_NablaDensity_extremal_mem
-- name    : GlobalTheory.NablaDensity.extremal_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:58:30.973996+00:00
-- url     : https://prove2.me/theorems/68f92756-f51c-567d-a848-c727c7bbc74f
-- title:
--   Nabla Density: extremal mem
-- statement:
--   The Nabla Density construction uses the extremal mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NablaSqEndomorphismEqSumGLOperators.lean#L175-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NablaSqEndomorphismEqSumGLOperators.lean#L175-L176

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_13.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorDualRepDualHighestWeightAtEmbedding
import Definitions.hex_28.hex_e5.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_FiniteDimensionalNablaSq
import Definitions.hex_2c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualWeylHighestWeightSpaceLineField
import Definitions.hex_8f.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NablaSqEndomorphismEqSumGLOperators
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e8.hex_ba.Thm_GlobalTheory_DualWeyl_extremal_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NablaDensity
variable (k : Type) [Field k] (N : ℕ) (lam : DomWeight N)

theorem GlobalTheory.NablaDensity.extremal_mem : extremal k N lam ∈ nablaSq k N lam := by sorry

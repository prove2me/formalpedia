-- Prove2me | Theorems.hex_c0.hex_c8.Thm_GlobalTheory_AlgWtBC_dualBC_tmul
-- name    : GlobalTheory.AlgWtBC.dualBC_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:20:47.802634+00:00
-- url     : https://prove2.me/theorems/c0c85604-00d6-58fe-aa48-6dbaea573210
-- title:
--   Alg Wt BC: dual BC tmul
-- statement:
--   The Alg Wt BC construction uses the dual BC tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIrreducibleBaseChangeWeightTensorDualRepOfEmbe.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIrreducibleBaseChangeWeightTensorDualRepOfEmbe.lean#L22-L24

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_1e.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_TwistedCharacterValue
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotypicFactorOfIsIrreduciblePiFiniteGroups
import Definitions.hex_cf.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContragredientIsIrreducibleFiniteDimensionalStatement
import Definitions.hex_d3.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorRepOfEmbeddingsIsIrreducibleStatement
import Definitions.hex_37.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIrreducibleBaseChangeWeightTensorDualRepOfEmbe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.AlgWtBC
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {G : Type} [Group G]
  {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem GlobalTheory.AlgWtBC.dualBC_tmul (a : K') (f : Module.Dual K V) (v : V) :
    dualBC (a ⊗ₜ[K] f) ((1 : K') ⊗ₜ[K] v) = a * algebraMap K K' (f v) := by sorry

-- Prove2me | Theorems.hex_4f.hex_47.Thm_GlobalTheory_StabInt_mem_KGL_of_mem_integralGL
-- name    : GlobalTheory.StabInt.mem_KGL_of_mem_integralGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:16:28.91978+00:00
-- url     : https://prove2.me/theorems/4f477bdc-e461-5a13-a4ba-f0c31cb80f72
-- title:
--   Stab Int: mem KGL of mem integral GL
-- statement:
--   The Stab Int construction uses the mem KGL of mem integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemMaxCompactGLOfCommuteEtaleCharpolyBounded.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemMaxCompactGLOfCommuteEtaleCharpolyBounded.lean#L35-L46

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_d0.hex_7d.Def_GroundTheory_AutomorphicForms_GLnLattice
import Definitions.hex_87.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCommutantMulIntegralConjugate
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_2d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaxCompactGLOfCommuteEtaleCharpolyBounded
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open ValuativeRel GroundTheory.Automorphic.GLnLocal
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.StabInt
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ}

theorem GlobalTheory.StabInt.mem_KGL_of_mem_integralGL {g : GL (Fin n) (w.adicCompletion E)} (hg : g ∈ integralGL (w.adicCompletion E) n) :
    g ∈ GlobalTheory.LFun.KGL w n := by sorry

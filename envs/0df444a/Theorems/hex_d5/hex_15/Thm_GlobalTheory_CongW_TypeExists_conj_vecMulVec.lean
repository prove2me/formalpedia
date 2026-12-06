-- Prove2me | Theorems.hex_d5.hex_15.Thm_GlobalTheory_CongW_TypeExists_conj_vecMulVec
-- name    : GlobalTheory.CongW.TypeExists.conj_vecMulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:49:13.124233+00:00
-- url     : https://prove2.me/theorems/d5153031-cc84-59e9-ad1c-4d5cad4a93f0
-- title:
--   Type Exists: conj vec Mul Vec
-- statement:
--   The Type Exists construction uses the conj vec Mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionFreeSurjZmod.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionFreeSurjZmod.lean#L61-L71

import Mathlib
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIntegralOpW
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_c2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMatrixNoInvariantSubspaceFiniteFieldStatement
import Definitions.hex_04.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAddHomZmodPrimePowOneOfNotIsUnitStatement
import Definitions.hex_20.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCongruenceKernelTraceCharacterStatement
import Definitions.hex_f3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruencePrimePowTorsionFreeStatement
import Definitions.hex_78.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntegralUnitPairingOfIrreducibleReductionAStatement
import Definitions.hex_b1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JacquetModuleCoinvariantsSubsingletonOfCharConjStatement
import Definitions.hex_28.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentRadicalFlagStabilizerStatement
import Definitions.hex_c9.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmalStatement
import Definitions.hex_34.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponentEigenvectorSplitPlaceStatement
import Definitions.hex_09.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionFreeSurjZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongW Formalism.UG
open Matrix
open GlobalTheory GlobalTheory.CongW GlobalTheory.CongW.TypeExists
variable {R : Type} [CommRing R]

theorem GlobalTheory.CongW.TypeExists.conj_vecMulVec {K : Type} [Field K] {a : ℕ} (W : Submodule K (Fin a → K))
    (g g' : Matrix (Fin a) (Fin a) K) (hgg' : g * g' = 1) (p q : Fin a → K)
    (hp : g *ᵥ p ∈ W) (hq : ∀ y, g *ᵥ y ∈ W → q ⬝ᵥ y = 0) :
    (∀ v, (g * vecMulVec p q * g') *ᵥ v ∈ W) ∧ ∀ v ∈ W, (g * vecMulVec p q * g') *ᵥ v = 0 := by sorry

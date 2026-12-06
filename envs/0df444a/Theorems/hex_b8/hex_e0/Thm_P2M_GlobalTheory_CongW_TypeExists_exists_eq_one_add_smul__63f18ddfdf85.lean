-- Prove2me | Theorems.hex_b8.hex_e0.Thm_P2M_GlobalTheory_CongW_TypeExists_exists_eq_one_add_smul__63f18ddfdf85
-- name    : P2M_GlobalTheory_CongW_TypeExists_exists_eq_one_add_smul__63f18ddfdf85
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:47:46.439479+00:00
-- url     : https://prove2.me/theorems/b8e0adc3-6c85-59ef-a15b-7d5dd6a0e9ab
-- title:
--   P2 M Global Theory Cong W Type Exists exists eq one add smul  63f18ddfdf85: P2 M Global Theory Cong W Type Exists exists eq one add smul  63f18ddfdf85
-- statement:
--   The P2 M Global Theory Cong W Type Exists exists eq one add smul  63f18ddfdf85 construction uses the P2 M Global Theory Cong W Type Exists exists eq one add smul  63f18ddfdf85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionFreeSurjZmod.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorsionFreeSurjZmod.lean#L39-L48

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
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem P2M_GlobalTheory_CongW_TypeExists_exists_eq_one_add_smul__63f18ddfdf85 {a : ℕ} (c : R) (g : GL (Fin a) R)
    (hg : g ∈ (Matrix.GeneralLinearGroup.map (n := Fin a) (Ideal.Quotient.mk (Ideal.span {c}))).ker) :
    ∃ x : Matrix (Fin a) (Fin a) R, (g : Matrix (Fin a) (Fin a) R) = 1 + c • x := by sorry

alias «GlobalTheory».«CongW».«TypeExists».«exists_eq_one_add_smul'» := P2M_GlobalTheory_CongW_TypeExists_exists_eq_one_add_smul__63f18ddfdf85

-- Prove2me | Theorems.hex_8e.hex_d2.Thm_GlobalTheory_KZ_ES_LevFin_exists_finset_span
-- name    : GlobalTheory.KZ.ES.LevFin.exists_finset_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:25:34.081108+00:00
-- url     : https://prove2.me/theorems/8ed2c144-936b-4589-a80a-a44df91c49a0
-- title:
--   Lev Fin: exists finset span
-- statement:
--   The Lev Fin construction uses the exists finset span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsetSpanPrincipalCongruenceLevelFunction.lean#L385-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFinsetSpanPrincipalCongruenceLevelFunction.lean#L385-L445

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuotientIntegralHolomorphic
import Definitions.hex_6f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneGermRingHomAndRestrict
import Definitions.hex_5f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnits
import Definitions.hex_8e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqDiscriminantPowMulEvalJInvariant
import Definitions.hex_77.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmpPropsStatement
import Definitions.hex_00.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneGermRingHomAndRestrictStatement
import Definitions.hex_8e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnitsStatement
import Definitions.hex_f5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MdifferentiableOfHasSomeLevelOverStatement
import Definitions.hex_9e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuotientIntegralHolomorphicStatement
import Definitions.hex_77.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JTLevelOneStatement
import Definitions.hex_cf.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularFunctionRingOverIffHasSomeLevelOverStatement
import Definitions.hex_98.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSomeLevelOverOfIntegralInvariantStatement
import Definitions.hex_91.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularDiscriminantPowMulSlashTwelveMulStatement
import Definitions.hex_8a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetSpanPrincipalCongruenceLevelFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.LevFin
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
open scoped MatrixGroups TensorProduct
open Matrix
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.ES.LevFin.exists_finset_span : ∀ {Ω : Type} [Field Ω]
    [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : _root_.GlobalTheory.KZ.Tower Ω ε),
    (∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ _root_.GlobalTheory.KZ.Hs ∧
      X.an X.jK = (φ : _root_.GlobalTheory.KZ.Mero)) → ∀ M : ℕ, 0 < M → ∃ T : Finset X.K,
      (∀ x ∈ T, _root_.GlobalTheory.KZ.ES.Lev X M x) ∧
      ∀ f : X.K, _root_.GlobalTheory.KZ.ES.Lev X M f →
        f ∈ Submodule.span (IntermediateField.adjoin Ω {X.jK}) (T : Set X.K) := by sorry

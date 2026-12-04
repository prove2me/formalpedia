-- Prove2me | Theorems.hex_bf.hex_9d.Thm_P2M_GlobalTheory_LeftEndJacquet_aeval_jac__eq_zero_of_surjective_89b64581e3ff
-- name    : P2M_GlobalTheory_LeftEndJacquet_aeval_jac__eq_zero_of_surjective_89b64581e3ff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:11.781505+00:00
-- url     : https://prove2.me/theorems/bf9d6495-fb45-5814-99cb-8834b7725065
-- title:
--   P2 M Global Theory Left End Jacquet aeval jac  eq zero of surjective 89b64581e3ff: P2 M Global Theory Left End Jacquet aeval jac  eq zero of surjective 89b64581e3ff
-- statement:
--   The P2 M Global Theory Left End Jacquet aeval jac  eq zero of surjective 89b64581e3ff construction uses the P2 M Global Theory Left End Jacquet aeval jac  eq zero of surjective 89b64581e3ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolic.lean#L61-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolic.lean#L61-L86

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSmoothQuotient
import Definitions.hex_14.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharacterIsolateStatement
import Definitions.hex_ac.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMirabolicInductionCharacterStatement
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LeftEndJacquet

theorem P2M_GlobalTheory_LeftEndJacquet_aeval_jac__eq_zero_of_surjective_89b64581e3ff : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {m a b : Type} [Fintype m] [DecidableEq m] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {V Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    (π' : Representation ℂ (GL m k) V) (τ : Representation ℂ (GL m k) Y) (f : π'.IntertwiningMap τ),
    Function.Surjective f → ∀ (e' : a ⊕ b ≃ m) (g : GL a k × GL b k) (q : Polynomial ℂ),
    Polynomial.aeval (jac₂ e' π' g) q = 0 → Polynomial.aeval (jac₂ e' τ g) q = 0 := by sorry

alias «GlobalTheory».«LeftEndJacquet».«aeval_jac₂_eq_zero_of_surjective» := P2M_GlobalTheory_LeftEndJacquet_aeval_jac__eq_zero_of_surjective_89b64581e3ff

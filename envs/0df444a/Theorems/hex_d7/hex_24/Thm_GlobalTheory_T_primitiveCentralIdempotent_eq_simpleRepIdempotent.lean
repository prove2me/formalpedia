-- Prove2me | Theorems.hex_d7.hex_24.Thm_GlobalTheory_T_primitiveCentralIdempotent_eq_simpleRepIdempotent
-- name    : GlobalTheory.T.primitiveCentralIdempotent_eq_simpleRepIdempotent
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:39:58.367972+00:00
-- url     : https://prove2.me/theorems/d7240307-e999-549e-8f87-ba1f64f4c538
-- title:
--   T: primitive Central Idempotent eq simple Rep Idempotent
-- statement:
--   The T construction uses the primitive Central Idempotent eq simple Rep Idempotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimitiveCentralIdempotentEqSimpleRepIdempotentStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimitiveCentralIdempotentEqSimpleRepIdempotentStatement.lean#L6-L7

import Mathlib
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimitiveCentralIdempotentEqSimpleRepIdempotent
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_9f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimitiveCentralIdempotentEqSimpleRepIdempotentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.primitiveCentralIdempotent_eq_simpleRepIdempotent : ∀ (g a : ℕ) [Fact g.Prime] (L : PairedCharacterCondition.LzData g) (τ : L.Irr a), ∃ ρ : FDRep ℂ (GL (Fin a) (ZMod g)), CategoryTheory.Simple ρ ∧ L.idem τ = Formalism.IrreducibleCountingLemmas.TYPES.zIdem ρ := by sorry

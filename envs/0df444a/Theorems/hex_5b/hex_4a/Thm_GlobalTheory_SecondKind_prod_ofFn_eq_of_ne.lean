-- Prove2me | Theorems.hex_5b.hex_4a.Thm_GlobalTheory_SecondKind_prod_ofFn_eq_of_ne
-- name    : GlobalTheory.SecondKind.prod_ofFn_eq_of_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:48:15.118939+00:00
-- url     : https://prove2.me/theorems/5b4a5ade-2156-5a1f-978e-97ba33c1da86
-- title:
--   Second Kind: prod of Fn eq of ne
-- statement:
--   The Second Kind construction uses the prod of Fn eq of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnInvSetOfSmoothAlongProdExp.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnInvSetOfSmoothAlongProdExp.lean#L12-L26

import Mathlib
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_07.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnInvSetOfSmoothAlongProdExp
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped ContDiff
open GlobalTheory GlobalTheory.SecondKind
open GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] {d : ℕ}

theorem GlobalTheory.SecondKind.prod_ofFn_eq_of_ne {M : Type*} [Monoid M] {k : ℕ} (f : Fin k → M) (i : Fin k)
    (h : ∀ j, j ≠ i → f j = 1) : (List.ofFn f).prod = f i := by sorry

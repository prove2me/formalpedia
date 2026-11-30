-- Prove2me | Theorems.hex_d3.hex_fa.Thm_GlobalTheory_AdeleSquarefree_zmod_of_forall_resS_eq_zero
-- name    : GlobalTheory.AdeleSquarefree.zmod_of_forall_resS_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:13:03.858181+00:00
-- url     : https://prove2.me/theorems/d3fa6115-a5c1-5841-ae89-3757790eac05
-- title:
--   Adele Squarefree: zmod of forall res S eq zero
-- statement:
--   The Adele Squarefree construction uses the zmod of forall res S eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralAdeleCongrZeroOfResiduesSquarefree.lean#L34-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralAdeleCongrZeroOfResiduesSquarefree.lean#L34-L62

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_97.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralAdeleCongrZeroOfResiduesSquarefree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
open GlobalTheory GlobalTheory.AdeleSquarefree

theorem GlobalTheory.AdeleSquarefree.zmod_of_forall_resS_eq_zero : ∀ (I : AutInst) (g : ℕ), g ≠ 0 →
    (∀ Q : Pl I.E, (g : 𝓞 I.E) ∈ Q.asIdeal → (g : 𝓞 I.E) ∉ Q.asIdeal ^ 2) →
    ∀ s : Formalism.L2.Herm.intAf I.F I.E, (∀ Q : Pl I.E, (g : 𝓞 I.E) ∈ Q.asIdeal → resS I.F Q s = 0) → ZMod' I g s := by sorry

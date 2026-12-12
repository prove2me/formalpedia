-- Prove2me | Theorems.hex_9b.hex_66.Thm_GlobalTheory_HighWtEmb_atHom_comm
-- name    : GlobalTheory.HighWtEmb.atHom_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:25:21.928948+00:00
-- url     : https://prove2.me/theorems/9b6618fb-480a-520b-9a26-b8a37824c530
-- title:
--   High Wt Emb: at Hom comm
-- statement:
--   The High Wt Emb construction uses the at Hom comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApplyCoefEqZeroOfCol.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ApplyCoefEqZeroOfCol.lean#L38-L41

import Mathlib
import Definitions.hex_15.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefHomGenHomMonomial
import Definitions.hex_41.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointRowWeightAntitoneOfMaxPotential
import Definitions.hex_34.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyCoefEqZeroOfCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.HighWt GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD
open scoped TensorProduct
open GlobalTheory GlobalTheory.HighWtEmb
variable {O : Type} [CommRing O] {ι : Type} [DecidableEq ι] {Nb : ι → Type} [∀ τ, AddCommGroup (Nb τ)] [∀ τ, Module O (Nb τ)]

theorem GlobalTheory.HighWtEmb.atHom_comm {τ σ : ι} (h : τ ≠ σ) (p : Module.End O (Nb τ)) (q : Module.End O (Nb σ)) :
    atHom τ p * atHom σ q = atHom σ q * atHom τ p := by sorry

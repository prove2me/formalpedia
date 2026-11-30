-- Prove2me | Theorems.hex_a1.hex_54.Thm_GlobalTheory_FlagConj_exists_unitary_of_gram
-- name    : GlobalTheory.FlagConj.exists_unitary_of_gram
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:19:21.756767+00:00
-- url     : https://prove2.me/theorems/a154ec0b-7c14-5c73-8e1f-35f7df741c55
-- title:
--   Flag Conj: exists unitary of gram
-- statement:
--   The Flag Conj construction uses the exists unitary of gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagsConjugateOfSameAdaptedModels.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagsConjugateOfSameAdaptedModels.lean#L16-L38

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagsConjugateOfSameAdaptedModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagConj
variable {E : Type} [Field E] [StarRing E] {n : ℕ}

theorem GlobalTheory.FlagConj.exists_unitary_of_gram {κ : Type} [Fintype κ] [DecidableEq κ] (hκ : Fintype.card κ = n)
    (J : Matrix (Fin n) (Fin n) E) (B B' : Matrix (Fin n) κ E) (G G' : Matrix κ κ E) (hG : G' * G = 1)
    (hB : Bᴴ * J * B = G) (hB' : B'ᴴ * J * B' = G) :
    ∃ γ : GL (Fin n) E, (γ : Matrix (Fin n) (Fin n) E)ᴴ * J * γ = J ∧ (γ : Matrix (Fin n) (Fin n) E) * B = B' := by sorry

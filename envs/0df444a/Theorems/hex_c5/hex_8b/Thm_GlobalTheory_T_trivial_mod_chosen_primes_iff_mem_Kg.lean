-- Prove2me | Theorems.hex_c5.hex_8b.Thm_GlobalTheory_T_trivial_mod_chosen_primes_iff_mem_Kg
-- name    : GlobalTheory.T.trivial_mod_chosen_primes_iff_mem_Kg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:53:01.122719+00:00
-- url     : https://prove2.me/theorems/c58b7566-8c5c-5f9a-a314-500f2aefc651
-- title:
--   T: trivial mod chosen primes iff mem Kg
-- statement:
--   The T construction uses the trivial mod chosen primes iff mem Kg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrivialModChosenPrimesIffMemKgStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrivialModChosenPrimesIffMemKgStatement.lean#L8-L9

import Mathlib
import Definitions.hex_61.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialModChosenPrimesIffMemKg
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_e9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialModChosenPrimesIffMemKgStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.trivial_mod_chosen_primes_iff_mem_Kg : ∀ (I : AutInst) (N : ℕ) (g : Fin 2 → ℕ) (Pl : Fin 2 → Type) (w : ∀ k, Pl k → HeightOneSpectrum (𝓞 I.E)) (fr : ∀ k v, PlFrame I N (g k) (w k v)), I.n = N → IsChoice I g Pl w → ∀ x ∈ I.Kset, (∀ k v (y : I.Lf) (h : I.fmat x *ᵥ (y : Fin I.n → _) ∈ I.Lf), (fr k v).c ⟨_, h⟩ = (fr k v).c y) ↔ x ∈ I.Kg (g 0 * g 1) := by sorry

-- Prove2me | Theorems.hex_8b.hex_ad.Thm_Formalism_MainNotions_S_Inh_hyp_transport_along_level_eq
-- name    : Formalism.MainNotions.S.Inh.hyp_transport_along_level_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:59:51.933611+00:00
-- url     : https://prove2.me/theorems/8bada733-3f18-57ff-8ffe-aa6a3a35633f
-- title:
--   Inh: hyp transport along level eq
-- statement:
--   The Inh construction uses the hyp transport along level eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L472-L476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L472-L476

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
variable (k0 r : ℕ) (Hp Hq : Type) [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [FiniteDimensional ℂ Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℂ Hq] [FiniteDimensional ℂ Hq]
    (σ : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hp →L[ℂ] Hp))
    (σ' : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hq →L[ℂ] Hq))

theorem Formalism.MainNotions.S.Inh.hyp_transport_along_level_eq (L : Lev) (e : L = levelFromCompactRepresentations k0 r Hp Hq σ σ') (u u' : Fin (k0 + 1) → ℝ) (I : Set ℝ)
    (H : HypC (levelFromCompactRepresentations k0 r Hp Hq σ σ') u u' I) :
    ∃ hk : L.k0 = k0, HypC L (fun i => u (Fin.cast (by rw [hk]) i)) (fun i => u' (Fin.cast (by rw [hk]) i)) I := by sorry

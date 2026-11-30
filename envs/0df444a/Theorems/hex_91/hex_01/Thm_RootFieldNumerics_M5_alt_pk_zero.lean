-- Prove2me | Theorems.hex_91.hex_01.Thm_RootFieldNumerics_M5_alt_pk_zero
-- name    : RootFieldNumerics.M5.alt_pk_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:59:28.573191+00:00
-- url     : https://prove2.me/theorems/9101f70c-35c0-5774-9647-5f3f6b66b040
-- title:
--   M5: alt pk zero
-- statement:
--   The M5 construction uses the alt pk zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/AltEqZero.lean#L79-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/AltEqZero.lean#L79-L91

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_60.hex_c6.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics RootFieldNumerics.M5
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem RootFieldNumerics.M5.alt_pk_zero (a : Ψ → Fin N → ℕ) (τ : Ψ) (ha : ∀ c : Fin N, a τ c = N - 1 - (c : ℕ)) (m : ℕ) (hm : 1 ≤ m)
    (G : RP Ψ N) : alt a (pk τ m * G) = 0 := by sorry

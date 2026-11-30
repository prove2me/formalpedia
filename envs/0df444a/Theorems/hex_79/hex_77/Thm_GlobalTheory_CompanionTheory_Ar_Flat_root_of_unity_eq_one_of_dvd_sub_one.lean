-- Prove2me | Theorems.hex_79.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_Flat_root_of_unity_eq_one_of_dvd_sub_one
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.root_of_unity_eq_one_of_dvd_sub_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:56:04.330955+00:00
-- url     : https://prove2.me/theorems/7977c71e-223c-47df-a993-f5282a66caee
-- title:
--   Flat: root of unity eq one of dvd sub one
-- statement:
--   The Flat construction uses the root of unity eq one of dvd sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ZarhinBundleKernelSecondCoordEquations.lean#L7-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ZarhinBundleKernelSecondCoordEquations.lean#L7-L41

import Mathlib
import Definitions.hex_5f.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ZarhinBundleKernelSecondCoordEquations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.root_of_unity_eq_one_of_dvd_sub_one :
    ∀ (E : Type) [Field E] [NumberField E] (u : 𝓞 E) (n M : ℕ),
      0 < n → u ^ n = 1 → 3 ≤ M → (M : 𝓞 E) ∣ u - 1 → u = 1 := by sorry

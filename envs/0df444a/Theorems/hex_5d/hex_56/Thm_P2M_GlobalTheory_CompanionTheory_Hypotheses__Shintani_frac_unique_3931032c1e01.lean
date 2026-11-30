-- Prove2me | Theorems.hex_5d.hex_56.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_frac_unique_3931032c1e01
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_frac_unique_3931032c1e01
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:09:07.914957+00:00
-- url     : https://prove2.me/theorems/5d560e8d-597d-541c-ba27-eabdd5f3ee23
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani frac unique 3931032c1e01: P2 M Global Theory Companion Theory Hypotheses  Shintani frac unique 3931032c1e01
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani frac unique 3931032c1e01 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani frac unique 3931032c1e01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L196-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L196-L201

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_frac_unique_3931032c1e01 {s s' : ℚ} {m m' : ℕ} (h0 : 0 < s) (h1 : s ≤ 1) (h0' : 0 < s') (h1' : s' ≤ 1) (e : s + m = s' + m') : m = m' := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«frac_unique» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_frac_unique_3931032c1e01

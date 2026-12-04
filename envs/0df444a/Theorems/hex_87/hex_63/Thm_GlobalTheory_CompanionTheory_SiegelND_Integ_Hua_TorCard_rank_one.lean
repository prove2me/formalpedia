-- Prove2me | Theorems.hex_87.hex_63.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_TorCard_rank_one
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.TorCard.rank_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:03:32.561863+00:00
-- url     : https://prove2.me/theorems/87634dcc-a6ee-540b-8519-7374b12e6914
-- title:
--   Tor Card: rank one
-- statement:
--   The Tor Card construction uses the rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorsionCardLeAbsNormPow.lean#L86-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorsionCardLeAbsNormPow.lean#L86-L208

import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_99.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorsionCardLeAbsNormPow
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.TorCard
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.TorCard.rank_one (𝔠 : Submodule (𝓞 K) K) (hfg : 𝔠.FG) (h0 : 𝔠 ≠ ⊥)
    (𝔞 : Ideal (𝓞 K)) (h𝔞 : 𝔞 ≠ ⊥) :
    Finite {x : K ⧸ 𝔠 // ∀ a ∈ 𝔞, a • x = 0} ∧
      Nat.card {x : K ⧸ 𝔠 // ∀ a ∈ 𝔞, a • x = 0} ≤ Ideal.absNorm 𝔞 := by sorry

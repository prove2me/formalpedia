-- Prove2me | Theorems.hex_95.hex_b3.Thm_GlobalTheory_CompanionTheory_LevBd_ad_C
-- name    : GlobalTheory.CompanionTheory.LevBd.ad_C
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:54:55.189183+00:00
-- url     : https://prove2.me/theorems/95b3ff6e-21ec-5eca-a553-2d3f96423b61
-- title:
--   Lev Bd: ad C
-- statement:
--   The Lev Bd construction uses the ad C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L53-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L53-L83

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevBd
variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
variable {A C : Bool → ι → ι → R} {Sx : ι → ι → Prop} [DecidableRel Sx] {r : Bool} {p q : ι}

theorem GlobalTheory.CompanionTheory.LevBd.ad_C (hcc : ∀ s a b t c d, C s a b * C t c d + C t c d * C s a b = 0)
    (hac : ∀ s a b t c d, A s a b * C t c d + C t c d * A s a b = if s = t ∧ a = c ∧ b = d ∧ Sx a b then 1 else 0)
    (c0 : ∀ s a b, ¬Sx a b → C s a b = 0) (hp : ∀ c, Sx p c ↔ Sx q c) (hq : ∀ a, Sx a p ↔ Sx a q)
    (u : Bool) (a c : ι) :
    adA A C r p q * C u a c - C u a c * adA A C r p q =
      (if q = a then C (xor r u) p c else 0) - (if c = p then C (xor r u) a q else 0) := by sorry

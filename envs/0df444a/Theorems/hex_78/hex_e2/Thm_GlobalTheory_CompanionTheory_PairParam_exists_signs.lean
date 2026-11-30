-- Prove2me | Theorems.hex_78.hex_e2.Thm_GlobalTheory_CompanionTheory_PairParam_exists_signs
-- name    : GlobalTheory.CompanionTheory.PairParam.exists_signs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:06:45.014139+00:00
-- url     : https://prove2.me/theorems/78e28516-cb92-5453-8def-c024088cfa9a
-- title:
--   Pair Param: exists signs
-- statement:
--   The Pair Param construction uses the exists signs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImgEqOfInvariant.lean#L17-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImgEqOfInvariant.lean#L17-L119

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalIntertwining
import Definitions.hex_e2.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImgEqOfInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix PositivityTheory.Rg.BcB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairParam
variable {A : Type} [Finite A]

theorem GlobalTheory.CompanionTheory.PairParam.exists_signs (ι : A → A) (hι : ∀ a, ι (ι a) = a) :
    ∃ (m : ℕ) (T : (Fin m → SignType) → Set A), (∀ e, ∀ a ∈ T e, ι a ∉ T e) ∧
      (∀ I : Set A, (∀ a ∈ I, ι a ∉ I) → ∃! e, T e = I) ∧ T 0 = ∅ ∧
      (∀ e e', T (sMeet e e') = T e ∩ T e') ∧ (∀ e e', SLe e e' → T e ⊆ T e') := by sorry

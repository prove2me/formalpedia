-- Prove2me | Theorems.hex_5d.hex_8e.Thm_GlobalTheory_CompanionTheory_QuotUnfold_tsum_enorm_eq
-- name    : GlobalTheory.CompanionTheory.QuotUnfold.tsum_enorm_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:08:55.159074+00:00
-- url     : https://prove2.me/theorems/5d8e45e2-7401-54cc-b8bd-800135cfae19
-- title:
--   Quot Unfold: tsum enorm eq
-- statement:
--   The Quot Unfold construction uses the tsum enorm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralTsumEnormNeTop.lean#L167-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralTsumEnormNeTop.lean#L167-L174

import Mathlib
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Pointwise
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotUnfold
variable {G : Type*} [Group G] {Γ Γ₀ : Subgroup G} {D : Set G}

theorem GlobalTheory.CompanionTheory.QuotUnfold.tsum_enorm_eq (hle : Γ₀ ≤ Γ) (hD : ∀ g : G, ∃! h : Γ₀, (h : G) * g ∈ D) (f : G → ℝ≥0∞)
    (hf : ∀ h ∈ Γ₀, ∀ g, f (h * g) = f g) (x : G) :
    ∑' γ : Γ, D.indicator f ((γ : G) * x) =
      ∑' q : Γ ⧸ Γ₀.subgroupOf Γ, f (((q.out : Γ) : G)⁻¹ * x) := by sorry

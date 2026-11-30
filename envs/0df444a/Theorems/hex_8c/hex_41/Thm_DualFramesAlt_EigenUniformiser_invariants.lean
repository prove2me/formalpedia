-- Prove2me | Theorems.hex_8c.hex_41.Thm_DualFramesAlt_EigenUniformiser_invariants
-- name    : DualFramesAlt.EigenUniformiser.invariants
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:29:27.654883+00:00
-- url     : https://prove2.me/theorems/8c41df93-7ddb-505a-aa48-eb071b92a7be
-- title:
--   Eigen Uniformiser: invariants
-- statement:
--   The Eigen Uniformiser construction uses the invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L164-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean#L164-L261

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] {Δ : Type*} [Group Δ] [Fintype Δ] [IsCyclic Δ]

theorem DualFramesAlt.EigenUniformiser.invariants (D : Data O Δ) (hs : IsUnit (Fintype.card Δ : O)) :
    (∀ f : PowerSeries O, (∀ δ, D.ρ δ f = f) ↔
        ∃ g : PowerSeries O, f = PowerSeries.subst (pi1 D hs ^ Fintype.card Δ) g) ∧
    (∀ f : PowerSeries O, (∀ δ, D.ρ δ f = f) ↔
        ∃ g : PowerSeries O, f = PowerSeries.subst (piPrime D) g) ∧
    (∀ f : PowerSeries O, ∃! a : Fin (Fintype.card Δ) → PowerSeries O,
        f = ∑ j : Fin (Fintype.card Δ), pi1 D hs ^ (j : ℕ) * PowerSeries.subst (pi1 D hs ^ Fintype.card Δ) (a j)) ∧
    (∀ f : PowerSeries O, (∀ δ, D.ρ δ f = f) → constantCoeff f = 0 →
        ∃ g : PowerSeries O, (∀ δ, D.ρ δ g = g) ∧ f = piPrime D * g) := by sorry

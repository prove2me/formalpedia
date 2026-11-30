-- Prove2me | Theorems.hex_8e.hex_ad.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_crit_alt
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.crit_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:32:44.19331+00:00
-- url     : https://prove2.me/theorems/8eadad2b-dc9a-5703-9f49-be3b2c20151d
-- title:
--   Standard Monomial Space: crit alt
-- statement:
--   The Standard Monomial Space construction uses the crit alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L952-L1018
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L952-L1018

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.crit_alt [NeZero r] {K : ℕ} [NeZero K] (R : Type) [CommRing R] [IsDomain R]
    (hA3 : ∀ (N n : ℕ) [NeZero n] (LL : Letters (Fin N)) (B : Fin N → ℕ) (th M : Fin N → ℤ), A3at R N n LL B th M)
    (m : ℤ → ℤ) (th : ℤ → ℝ)
    (A : MvPolynomial (ℤ × Fin r) R) (G : MvPolynomial (ℤ × Fin K) R) (M : ℤ → ℤ)
    (hA : A ∈ supported R {v : ℤ × Fin r | v.1 ∈ F.letters j})
    (hG : G ∈ supported R {v : ℤ × Fin K | v.1 ∈ F.letters j ∧ ¬ F.IsW j v.1})
    (hc : ∀ x ∈ F.letters j, ¬ F.IsW j x →
      (Even x → lam1S LZ {y | y ≤ x} G ≤ ((M x : ℤ) : WithBot ℤ) ∧
          ((M x + m x : ℤ) : WithTop ℤ) ≤ valS LZ {y | y < x} A) ∧
      (¬ Even x → lam1S LZ {y | y < x} G ≤ ((M x : ℤ) : WithBot ℤ) ∧
          ((M x + m x : ℤ) : WithTop ℤ) ≤ valS LZ {y | y ≤ x} A) ∧
      geR (valS LZ {y | y < x} A) (th x)) :
    plEmb R r K A * nmEmb R r K G ∈
      Submodule.map (segRen F j R (r + K)).toLinearMap (XXZ R (segPairs0 F j K m th)) := by sorry

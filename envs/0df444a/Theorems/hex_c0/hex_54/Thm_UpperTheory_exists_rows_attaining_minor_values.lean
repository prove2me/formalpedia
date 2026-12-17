-- Prove2me | Theorems.hex_c0.hex_54.Thm_UpperTheory_exists_rows_attaining_minor_values
-- name    : UpperTheory.exists_rows_attaining_minor_values
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:23:30.760682+00:00
-- url     : https://prove2.me/theorems/c0549165-8165-5abf-8ec8-37ceda8145eb
-- title:
--   Upper Theory: exists rows attaining minor values
-- statement:
--   The Upper Theory construction uses the exists rows attaining minor values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsRowsAttainingMinorValues.lean#L62-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsRowsAttainingMinorValues.lean#L62-L94

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_cc.hex_0f.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsRowsAttainingMinorValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame

theorem UpperTheory.exists_rows_attaining_minor_values :
    ∀ (K : Type) [Field K] (w : AbsoluteValue K ℝ), IsNonarchimedean w → ∀ (n r : ℕ) (X : Matrix (Fin n) (Fin r) K) (ν : ℕ → ℝ), (∀ k, k ≤ r → 0 < ν k) → (∀ k (hk : k ≤ r) σ, w (colMinor X k hk σ) ≤ ν k) → (∀ k (hk : k ≤ r), ∃ σ, w (colMinor X k hk σ) = ν k) → ∃ σ : Fin r → Fin n, ∀ k (hk : k ≤ r), w (lead X σ k hk) = ν k := by sorry

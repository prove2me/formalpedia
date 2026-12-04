-- Prove2me | Theorems.hex_69.hex_f8.Thm_Formalism_L2_Col_hlat_orth_fin
-- name    : Formalism.L2.Col.hlat_orth_fin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:14:15.641737+00:00
-- url     : https://prove2.me/theorems/69f86d2c-2fff-5554-82e3-94d5161a9953
-- title:
--   Col: hlat orth fin
-- statement:
--   The Col construction uses the hlat orth fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzoPairAtZeroRight.lean#L46-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzoPairAtZeroRight.lean#L46-L71

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] (A : HLat K)
variable {A} {γ : Type} [DecidableEq γ] (N : γ → Submodule (𝓞 K) A.V)

theorem Formalism.L2.Col.hlat_orth_fin (hA : FrameOK A) (hfg : ∀ c, (N c).FG) (hne : ∀ c, N c ≠ ⊥)
    (horth : ∀ c c', c ≠ c' → ∀ x ∈ N c, ∀ y ∈ N c', ∀ v, majAt A.b A.X v x y = 0) (s : Finset γ) :
    Formalism.HN.deg (realize A.b A.X) (⨆ c ∈ s, N c) = ∑ c ∈ s, Formalism.HN.deg (realize A.b A.X) (N c) ∧
    (s.Nonempty → (⨆ c ∈ s, N c) ≠ ⊥ ∧ ∀ θ : ℝ, (∀ c ∈ s, Formalism.HN.muMax (realize A.b A.X) (N c) ≤ θ) →
      Formalism.HN.muMax (realize A.b A.X) (⨆ c ∈ s, N c) ≤ θ) := by sorry

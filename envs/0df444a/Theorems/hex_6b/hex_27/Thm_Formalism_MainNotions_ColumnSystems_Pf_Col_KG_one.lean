-- Prove2me | Theorems.hex_6b.hex_27.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_KG_one
-- name    : Formalism.MainNotions.ColumnSystems.Pf.Col.KG_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:54:44.556838+00:00
-- url     : https://prove2.me/theorems/6b27c4af-76f0-52f8-9e4f-9b3e37dbb392
-- title:
--   Col: KG one
-- statement:
--   The Col construction uses the KG one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/KGShift.lean#L112-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/KGShift.lean#L112-L149

import Definitions.hex_5b.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_CanonicalTranslateJetIdentity
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Mathlib
import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {n : ℕ} {P : Type} [CommRing P]

theorem Formalism.MainNotions.ColumnSystems.Pf.Col.KG_one (c : ℤ) (ν : ℕ → ℤ) (h0 : ν 0 = 0) (hm : ∀ t, ν t ≤ ν (t + 1)) (hs : ℕ → ℕ)
    (hhs : ∀ t, hs t = if c ≤ ν t then 1 else 0) (x : ℕ → Fin 1 → P) :
    ∀ t, KG c hs x t (if 1 ≤ c ∧ c ≤ ν t then {0} else ∅) = ∏ i ∈ range t, if ν i < c ∧ c ≤ ν (i + 1) then x i 0 else 1
  := by sorry

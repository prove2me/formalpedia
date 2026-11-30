-- Prove2me | Theorems.hex_57.hex_c3.Thm_Formalism_MainNotions_ColumnSystems_Pf_cl_prod_le
-- name    : Formalism.MainNotions.ColumnSystems.Pf.cl_prod_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:13:58.33227+00:00
-- url     : https://prove2.me/theorems/57c37566-827d-5094-87e5-0bbfce45bf11
-- title:
--   Pf: cl prod le
-- statement:
--   The Pf construction uses the cl prod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountLow.lean#L430-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountLow.lean#L430-L472

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.ColumnSystems.Pf.cl_prod_le {α τ : Type*} (P : α → Prop) [DecidablePred P] (w : α → ℚ) (hw : ∀ a, P a → 0 < w a) (J : ℕ) (c : ℕ → ℚ)
    (hc : ∀ n, 0 < c n) (G : τ → ℚ) (hG0 : ∀ t, 0 ≤ G t) (hGfin : (Function.support G).Finite) (Ψ : α × ℕ → τ)
    (hinj : Set.InjOn Ψ {t | P t.1 ∧ t.2 ≤ J}) (hval : ∀ t : α × ℕ, P t.1 → t.2 ≤ J → G (Ψ t) = w t.1 * c t.2) :
    (∑ᶠ a, if P a then w a else 0) * ∑ jp ∈ range (J + 1), c jp ≤ ∑ᶠ t, G t := by sorry

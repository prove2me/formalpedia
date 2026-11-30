-- Prove2me | Theorems.hex_89.hex_f8.Thm_Formalism_MainNotions_ColumnSystems_Pf_finsum_le_of_inj
-- name    : Formalism.MainNotions.ColumnSystems.Pf.finsum_le_of_inj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:23:14.004549+00:00
-- url     : https://prove2.me/theorems/89f8163d-4183-52c0-bb20-592baea7acf7
-- title:
--   Pf: finsum le of inj
-- statement:
--   The Pf construction uses the finsum le of inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L10-L27

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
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
open Formalism.MainNotions.G Function

theorem Formalism.MainNotions.ColumnSystems.Pf.finsum_le_of_inj {α τ : Type*} (F : α → ℚ) (G : τ → ℚ) (Φ : α → τ) (hG0 : ∀ t, 0 ≤ G t)
    (hGfin : (support G).Finite) (hinj : Set.InjOn Φ (support F)) (hFG : ∀ a ∈ support F, F a = G (Φ a)) :
    (support F).Finite ∧ ∑ᶠ a, F a ≤ ∑ᶠ t, G t := by sorry

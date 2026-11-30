-- Prove2me | Theorems.hex_75.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_strip_cons
-- name    : Formalism.MainNotions.ColumnSystems.Pf.strip_cons
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:13:16.638962+00:00
-- url     : https://prove2.me/theorems/75b286b6-8dd4-5452-9da4-ea0119aefc01
-- title:
--   Pf: strip cons
-- statement:
--   The Pf construction uses the strip cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KLettersDegEven.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/KLettersDegEven.lean#L9-L30

import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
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

theorem Formalism.MainNotions.ColumnSystems.Pf.strip_cons {r : ℕ} {nu mu : Fin r → ℤ} {g e : ℕ} (h : Strip nu mu g) {f f' : ℤ} (h1 : f ≤ f')
    (h2 : ∀ c : Fin r, c.val = 0 → nu c ≤ f) (he : f' - f + g = e) :
    Strip (Fin.cons f' nu : Fin (r + 1) → ℤ) (Fin.cons f mu) e := by sorry

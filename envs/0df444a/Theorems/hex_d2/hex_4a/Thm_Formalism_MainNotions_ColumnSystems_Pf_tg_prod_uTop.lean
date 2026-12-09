-- Prove2me | Theorems.hex_d2.hex_4a.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_prod_uTop
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tg_prod_uTop
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:29:42.787591+00:00
-- url     : https://prove2.me/theorems/d24a10eb-26e0-5420-bcfb-9bf92d42b97e
-- title:
--   Pf: tg prod u Top
-- statement:
--   The Pf construction uses the tg prod u Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TgProdPlaces.lean#L82-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TgProdPlaces.lean#L82-L96

import Definitions.hex_dc.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCore
import Definitions.hex_60.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TgProdPlaces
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
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.tg_prod_uTop {M : Type} [CommMonoid M] {s : ℕ} (S : SegData s) (g : Fin s → M) :
    ∏ l : Fin S.t, g (uTop S l) = ∏ i : Fin s, if S.sigma ≤ i.val then g i else 1 := by sorry

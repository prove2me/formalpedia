-- Prove2me | Theorems.hex_ab.hex_f8.Thm_Formalism_L2_FormalSeriesBounds_van_ev_left
-- name    : Formalism.L2.FormalSeriesBounds.van_ev_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T00:46:44.952849+00:00
-- url     : https://prove2.me/theorems/abf8467d-e84c-4f05-b56e-9d3c105e70aa
-- title:
--   Formal Series Bounds: van ev left
-- statement:
--   The Formal Series Bounds construction uses the van ev left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePHStab.lean#L458-L471
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePHStab.lean#L458-L471

import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_0a.hex_64.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePHStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C]
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.van_ev_left {h : PS C 2 dd}
    (hh : ∀ (g : Fin 2) (e : Fin 2 × Fin dd →₀ ℕ), (∀ s ∈ e.support, s.1 ≠ g) → coeff e h = 0)
    {φ : Pt C 1 dd} (hφ : ∀ i, constantCoeff (φ i) = 0) :
    Van (Tg dd 0) (ev (n := 2) ![comp1 φ (pt C dd 0), pt C dd 1] h) := by sorry

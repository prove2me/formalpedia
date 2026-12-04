-- Prove2me | Theorems.hex_c0.hex_f2.Thm_PositivityTheory_Sph_orb_mul
-- name    : PositivityTheory.Sph.orb_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:48:59.323675+00:00
-- url     : https://prove2.me/theorems/c0f2de6e-54db-5f1c-bbcf-0a3440efb5d1
-- title:
--   Sph: orb mul
-- statement:
--   The Sph construction uses the orb mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L52-L62

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
variable {G : Type} [Group G]

theorem PositivityTheory.Sph.orb_mul {H : Subgroup G} {a b : G} (ha : a ∈ H) (hb : b ∈ H) (y : G) : orb H (a * y * b) = orb H y := by sorry

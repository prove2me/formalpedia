-- Prove2me | Theorems.hex_b1.hex_a4.Thm_PositivityTheory_Sph_out_cosT
-- name    : PositivityTheory.Sph.out_cosT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:46:36.405267+00:00
-- url     : https://prove2.me/theorems/b1a4f8b0-d9c2-53ad-800d-981622345eb2
-- title:
--   Sph: out cos T
-- statement:
--   The Sph construction uses the out cos T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L75-L80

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

theorem PositivityTheory.Sph.out_cosT {P K : Subgroup G} {x : G} {d : G ⧸ (P ⊓ K)} (hd : d ∈ cosT P K x) :
    Quotient.out d ∈ P ∧ Quotient.out d ∈ dblK K x := by sorry

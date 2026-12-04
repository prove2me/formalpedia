-- Prove2me | Theorems.hex_6b.hex_ff.Thm_PositivityTheory_Sph_orb_sub_cosT
-- name    : PositivityTheory.Sph.orb_sub_cosT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:49:06.743151+00:00
-- url     : https://prove2.me/theorems/6bff95fe-42cd-509e-9c38-962da9552f50
-- title:
--   Sph: orb sub cos T
-- statement:
--   The Sph construction uses the orb sub cos T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L82-L88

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

theorem PositivityTheory.Sph.orb_sub_cosT {P K : Subgroup G} {x : G} {d : G ⧸ (P ⊓ K)} (hd : d ∈ cosT P K x) :
    orb (P ⊓ K) (Quotient.out d)⁻¹ ⊆ cosT P K x⁻¹ := by sorry

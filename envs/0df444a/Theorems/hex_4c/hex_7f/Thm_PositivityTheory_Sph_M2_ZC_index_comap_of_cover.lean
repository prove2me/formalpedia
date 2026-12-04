-- Prove2me | Theorems.hex_4c.hex_7f.Thm_PositivityTheory_Sph_M2_ZC_index_comap_of_cover
-- name    : PositivityTheory.Sph.M2.ZC.index_comap_of_cover
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:13:49.015559+00:00
-- url     : https://prove2.me/theorems/4c7fc2bf-c729-5c90-8914-f5a21960b73a
-- title:
--   ZC: index comap of cover
-- statement:
--   The ZC construction uses the index comap of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/IndexComapOfCover.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/IndexComapOfCover.lean#L9-L25

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_be.hex_da.Def_Development_WeilBound_ThetaLifts_SphericalLattices_IndexComapOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.ZC
open Matrix Formalism.UG

theorem PositivityTheory.Sph.M2.ZC.index_comap_of_cover {A G : Type*} [Group A] [Group G] (f : A →* G) (H : Subgroup G)
    (h : ∀ g, ∃ a, (f a)⁻¹ * g ∈ H) : (H.comap f).index = H.index := by sorry

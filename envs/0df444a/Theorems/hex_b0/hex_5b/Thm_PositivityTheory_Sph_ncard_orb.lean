-- Prove2me | Theorems.hex_b0.hex_5b.Thm_PositivityTheory_Sph_ncard_orb
-- name    : PositivityTheory.Sph.ncard_orb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:49:18.712535+00:00
-- url     : https://prove2.me/theorems/b05b6ae8-fa3f-5cd7-9dd5-8c235051f894
-- title:
--   Sph: ncard orb
-- statement:
--   The Sph construction uses the ncard orb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L26-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/FunCount.lean#L26-L50

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem PositivityTheory.Sph.ncard_orb (H : Subgroup G) (y : G) : (orb H y).ncard = (H.map (MulAut.conj y).toMonoidHom).relIndex H := by sorry

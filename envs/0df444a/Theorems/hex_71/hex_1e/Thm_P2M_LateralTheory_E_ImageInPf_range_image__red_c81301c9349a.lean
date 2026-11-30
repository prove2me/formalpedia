-- Prove2me | Theorems.hex_71.hex_1e.Thm_P2M_LateralTheory_E_ImageInPf_range_image__red_c81301c9349a
-- name    : P2M_LateralTheory_E_ImageInPf_range_image__red_c81301c9349a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:30:38.25922+00:00
-- url     : https://prove2.me/theorems/711e0f8a-593d-5f1a-8dbd-9f7773b9559c
-- title:
--   P2 M Lateral Theory E Image In Pf range image  red c81301c9349a: P2 M Lateral Theory E Image In Pf range image  red c81301c9349a
-- statement:
--   The P2 M Lateral Theory E Image In Pf range image  red c81301c9349a construction uses the P2 M Lateral Theory E Image In Pf range image  red c81301c9349a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ImageInPf.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ImageInPf.lean#L76-L82

import Definitions.hex_f5.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_IsClosedImmersionOfCover
import Definitions.hex_b0.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_ImageInPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.ImageInPf

theorem P2M_LateralTheory_E_ImageInPf_range_image__red_c81301c9349a {V Y : Scheme.{0}} [IsReduced V] (γ : V ⟶ Y) :
    Set.range γ.imageι ⊆ closure (Set.range γ) := by sorry

alias «LateralTheory».«E».«ImageInPf».«range_imageι_red» := P2M_LateralTheory_E_ImageInPf_range_image__red_c81301c9349a

-- Prove2me | Theorems.hex_bf.hex_c5.Thm_LateralTheory_E_ImageInPf_ker_restrict_red
-- name    : LateralTheory.E.ImageInPf.ker_restrict_red
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:25:42.189376+00:00
-- url     : https://prove2.me/theorems/bfc528fc-630a-599c-b185-381658db9c37
-- title:
--   Image In Pf: ker restrict red
-- statement:
--   The Image In Pf construction uses the ker restrict red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ImageInPf.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ImageInPf.lean#L45-L50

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

theorem LateralTheory.E.ImageInPf.ker_restrict_red {V Y : Scheme.{0}} [IsReduced V] (γ : V ⟶ Y) (O : Y.Opens) (U : O.toScheme.affineOpens) :
    (γ ∣_ O).ker.ideal U = γ.ker.ideal ⟨O.ι ''ᵁ U, U.2.image_of_isOpenImmersion _⟩ := by sorry

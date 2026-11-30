-- Prove2me | Theorems.hex_8c.hex_52.Thm_LateralTheory_E_ReducedOfSmooth_LeafReducedSmooth_of
-- name    : LateralTheory.E.ReducedOfSmooth.LeafReducedSmooth_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:25.22013+00:00
-- url     : https://prove2.me/theorems/8c526b93-2e44-5bce-91da-1e1122dac254
-- title:
--   Reduced Of Smooth: Leaf Reduced Smooth of
-- statement:
--   The Reduced Of Smooth construction uses the Leaf Reduced Smooth of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ReducedOfSmooth.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ReducedOfSmooth.lean#L9-L14

import Definitions.hex_24.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LeafReducedSmooth
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_2f.hex_d6.Def_Development_EtaleCohomology_EtaleSheaves_ReducedOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.ReducedOfSmooth

theorem LateralTheory.E.ReducedOfSmooth.LeafReducedSmooth_of : LateralTheory.E.QuasiFiniteDescent.LeafReducedSmooth := by sorry

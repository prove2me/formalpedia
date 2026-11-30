-- Prove2me | Theorems.hex_8c.hex_0b.Thm_LateralTheory_E_LeafCoordsPointResPf_pick
-- name    : LateralTheory.E.LeafCoordsPointResPf.pick
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:00:05.145543+00:00
-- url     : https://prove2.me/theorems/8c0be4bf-038e-5991-98dd-6bf11047c3e7
-- title:
--   Leaf Coords Point Res Pf: pick
-- statement:
--   The Leaf Coords Point Res Pf construction uses the pick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPf.lean#L28-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPf.lean#L28-L49

import Definitions.hex_d7.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPf
import Definitions.hex_d0.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct

theorem LateralTheory.E.LeafCoordsPointResPf.pick {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (d : ℕ)
    (g : ι → V) (i0 : ι) (hs : Submodule.span K (Set.range g) = ⊤)
    (hd : Module.finrank K V ≤ d) : ∃ f : Fin d → ι, Submodule.span K (Set.range (g ∘ f)) = ⊤ := by sorry

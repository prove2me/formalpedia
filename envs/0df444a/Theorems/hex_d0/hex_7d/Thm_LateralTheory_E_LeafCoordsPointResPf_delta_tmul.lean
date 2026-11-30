-- Prove2me | Theorems.hex_d0.hex_7d.Thm_LateralTheory_E_LeafCoordsPointResPf_delta_tmul
-- name    : LateralTheory.E.LeafCoordsPointResPf.delta_tmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:04:01.722016+00:00
-- url     : https://prove2.me/theorems/d07d3ebb-2ecd-4daf-9bdb-64be29821015
-- title:
--   Leaf Coords Point Res Pf: delta tmul
-- statement:
--   The Leaf Coords Point Res Pf construction uses the delta tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfDelta.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfDelta.lean#L23-L25

import Definitions.hex_d0.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPf
import Definitions.hex_f6.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfDelta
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
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (P : Ideal B) [P.IsPrime]

theorem LateralTheory.E.LeafCoordsPointResPf.delta_tmul (hIP : I ≤ P) (k : P.ResidueField) (x : I) :
    delta (A := A) I P hIP (k ⊗ₜ x) = k • ((1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B (x : B)) := by sorry

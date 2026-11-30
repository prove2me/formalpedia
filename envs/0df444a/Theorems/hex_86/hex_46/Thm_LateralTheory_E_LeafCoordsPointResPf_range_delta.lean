-- Prove2me | Theorems.hex_86.hex_46.Thm_LateralTheory_E_LeafCoordsPointResPf_range_delta
-- name    : LateralTheory.E.LeafCoordsPointResPf.range_delta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:02:40.594368+00:00
-- url     : https://prove2.me/theorems/8646a0e6-d49c-5091-8c31-af23d1fb63fc
-- title:
--   Leaf Coords Point Res Pf: range delta
-- statement:
--   The Leaf Coords Point Res Pf construction uses the range delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfDelta.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfDelta.lean#L72-L76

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

theorem LateralTheory.E.LeafCoordsPointResPf.range_delta (hIP : I ≤ P) : LinearMap.range (delta (A := A) I P hIP) =
    Submodule.span P.ResidueField (Set.range fun x : I =>
      (1 : P.ResidueField) ⊗ₜ[B] KaehlerDifferential.D A B (x : B)) := by sorry

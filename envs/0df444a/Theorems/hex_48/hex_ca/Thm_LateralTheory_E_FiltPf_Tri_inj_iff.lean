-- Prove2me | Theorems.hex_48.hex_ca.Thm_LateralTheory_E_FiltPf_Tri_inj_iff
-- name    : LateralTheory.E.FiltPf.Tri.inj_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T15:48:19.618441+00:00
-- url     : https://prove2.me/theorems/48ca9748-0dfb-5706-ac20-a2bc77f8c136
-- title:
--   Tri: inj iff
-- statement:
--   The Tri construction uses the inj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltPf.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltPf.lean#L21-L27

import Definitions.hex_7f.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_TruncationPieces
import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeZeroPf
import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces
open LateralTheory LateralTheory.E LateralTheory.E.FiltPf
open LateralTheory.E.FiltPf.Tri
open Pretriangulated
universe u v
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, Functor.Additive (CategoryTheory.shiftFunctor D n)] [Pretriangulated D]
omit [HasZeroObject D] [HasShift D ℤ] [∀ (n : ℤ), (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]

theorem LateralTheory.E.FiltPf.Tri.inj_iff {A B X : D} (g : A ⟶ B) :
    Function.Injective (fun x : B ⟶ X => g ≫ x) ↔ ∀ x : B ⟶ X, g ≫ x = 0 → x = 0 := by sorry

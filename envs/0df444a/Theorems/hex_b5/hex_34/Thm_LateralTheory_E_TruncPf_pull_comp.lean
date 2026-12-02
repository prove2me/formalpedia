-- Prove2me | Theorems.hex_b5.hex_34.Thm_LateralTheory_E_TruncPf_pull_comp
-- name    : LateralTheory.E.TruncPf.pull_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T15:55:58.341248+00:00
-- url     : https://prove2.me/theorems/b53409a6-3e74-50e0-a605-3480b220d5ca
-- title:
--   Trunc Pf: pull comp
-- statement:
--   The Trunc Pf construction uses the pull comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncPf.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncPf.lean#L26-L29

import Definitions.hex_45.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_FiltPf
import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.TruncationPieces LateralTheory.E.FiltPf
open CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.TruncPf
variable (R : Type) [CommRing R] (F : Shv R)

theorem LateralTheory.E.TruncPf.pull_comp {K L M : Cx R} (f : K ⟶ L) (g : L ⟶ M) (m : ℤ) (x : HK R M F m) :
    HK.pull R (f ≫ g) F m x = HK.pull R f F m (HK.pull R g F m x) := by sorry

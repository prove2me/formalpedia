-- Prove2me | Theorems.hex_83.hex_ee.Thm_LateralTheory_E_LeafSurj0WPf_core
-- name    : LateralTheory.E.LeafSurj0WPf.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:30:07.422367+00:00
-- url     : https://prove2.me/theorems/83eeb5cf-a252-5f00-9019-44dddef2c9db
-- title:
--   Leaf Surj0 WPf: core
-- statement:
--   The Leaf Surj0 WPf construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResZeroOfRange.lean#L86-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResZeroOfRange.lean#L86-L122

import Definitions.hex_9f.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_CovOfPoints
import Definitions.hex_b1.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_LeafNegPf
import Definitions.hex_43.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_PointDetect0Of
import Definitions.hex_a8.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeExactPf
import Definitions.hex_d2.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPtPf
import Definitions.hex_3b.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafOfRingsLocSurjPf
import Definitions.hex_e4.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_LeafOfRingsLocInjPf
import Definitions.hex_2d.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwAdjPf
import Definitions.hex_e3.hex_61.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwGenPf
import Definitions.hex_5a.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwFieldZPf
import Definitions.hex_97.hex_c0.Def_Development_EtaleCohomology_EtaleSheaves_ResZeroOfRange
import Theorems.hex_bf.hex_21.Thm_LateralTheory_E_E8_TwSec_Gen_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafSurj0WPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.E8.TwSec

theorem LateralTheory.E.LeafSurj0WPf.core (h9 : A9) (q : ℕ) [NeZero q] (i : ℤ) {B W Y : Scheme.{0}} (ι : W ⟶ B) (P : Y ⟶ B) [IsProper P]
    (U : B.Etale) (y : Hrel (ZMod q) (sch.map (prU P ι U)) (tw q i) 0) (x : U.left) (hx : U.hom x ∈ Set.range ι) :
    ∃ (U' : B.Etale) (a : U' ⟶ U), x ∈ Set.range a.left ∧
      ∀ (U'' : B.Etale) (b : U'' ⟶ U'), rY q i P ι (b ≫ a) 0 y = 0 := by sorry

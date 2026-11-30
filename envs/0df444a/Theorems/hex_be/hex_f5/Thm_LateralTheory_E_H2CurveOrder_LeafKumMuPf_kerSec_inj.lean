-- Prove2me | Theorems.hex_be.hex_f5.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuPf_kerSec_inj
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuPf.kerSec_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:50:53.802232+00:00
-- url     : https://prove2.me/theorems/bef5a791-7875-5cf4-92fa-24b9efaba16f
-- title:
--   Leaf Kum Mu Pf: ker Sec inj
-- statement:
--   The Leaf Kum Mu Pf construction uses the ker Sec inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuPf.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuPf.lean#L13-L16

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Definitions.hex_e0.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.H2CurveOrder.LeafKumMuPf.kerSec_inj {F G : Shv R} (φ : F ⟶ G) (U : Scheme.{0}) :
    Function.Injective (Sec.map (kernel.ι φ) (U := U)) := by sorry

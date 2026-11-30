-- Prove2me | Theorems.hex_8a.hex_04.Thm_LateralTheory_E_LeafCov1Pf_exists_lift
-- name    : LateralTheory.E.LeafCov1Pf.exists_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:22.386917+00:00
-- url     : https://prove2.me/theorems/8a0475ea-b67e-56c1-9391-42c5304a56b2
-- title:
--   Leaf Cov1 Pf: exists lift
-- statement:
--   The Leaf Cov1 Pf construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCov1Of.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCov1Of.lean#L9-L24

import Definitions.hex_60.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingOf
import Definitions.hex_23.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LeafCov1Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafCov1Pf
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf

theorem LateralTheory.E.LeafCov1Pf.exists_lift {B W : Type} [CommRing B] [CommRing W] (α : B →+* W) (I : Ideal B)
    (hQ : QIso α I) (p : Ideal B) [hp : p.IsPrime] (hI : I ≤ p) :
    ∃ q : Ideal W, q.IsPrime ∧ q.comap α = p := by sorry

-- Prove2me | Theorems.hex_7b.hex_45.Thm_LateralTheory_E_EqvQAPf_prim_of_aic
-- name    : LateralTheory.E.EqvQAPf.prim_of_aic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:05.556142+00:00
-- url     : https://prove2.me/theorems/7b45f01d-5ceb-4589-b00b-719d2595f877
-- title:
--   Eqv QAPf: prim of aic
-- statement:
--   The Eqv QAPf construction uses the prim of aic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EqvQAPf.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EqvQAPf.lean#L8-L18

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_1c.hex_ac.Def_Development_EtaleCohomology_EtaleSheaves_EqvQAPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.EqvQAPf

theorem LateralTheory.E.EqvQAPf.prim_of_aic (q : ℕ) [NeZero q] (S : Type) [CommRing S] (hS : AIC S) (hq : IsUnit (q : S)) :
    Nonempty (Prim q S) := by sorry

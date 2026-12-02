-- Prove2me | Theorems.hex_70.hex_3b.Thm_LateralTheory_E_FPColimPf_colim_mkU
-- name    : LateralTheory.E.FPColimPf.colim_mkU
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T15:47:30.450129+00:00
-- url     : https://prove2.me/theorems/703b3646-f454-53bc-b823-c8d73ab4f025
-- title:
--   FPColim Pf: colim mk U
-- statement:
--   The FPColim Pf construction uses the colim mk U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FPColimPf.lean#L206-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FPColimPf.lean#L206-L207

import Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CompPf
import Definitions.hex_9a.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_FPColimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MvPolynomial
open LateralTheory LateralTheory.E LateralTheory.E.FPColimPf
attribute [local instance] Classical.propDecidable
variable (X : CommRingCat.{0}) (A : Type) [CommRing A] [Algebra X A]
variable {X}

theorem LateralTheory.E.FPColimPf.colim_mkU : (FP X).colimitsOfShape (Idx X A) (mkU X A) := by sorry

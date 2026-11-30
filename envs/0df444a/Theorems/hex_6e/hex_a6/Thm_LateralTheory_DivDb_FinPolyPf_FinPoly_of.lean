-- Prove2me | Theorems.hex_6e.hex_a6.Thm_LateralTheory_DivDb_FinPolyPf_FinPoly_of
-- name    : LateralTheory.DivDb.FinPolyPf.FinPoly_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:49:33.831207+00:00
-- url     : https://prove2.me/theorems/6ea6567e-2991-5c27-bfca-fae2eac5a130
-- title:
--   Fin Poly Pf: Fin Poly of
-- statement:
--   The Fin Poly Pf construction uses the Fin Poly of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinPolyPf.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinPolyPf.lean#L33-L47

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_7e.hex_74.Def_Development_EtaleCohomology_DivisorCycles_FinPolyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.FinPolyPf
variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}

theorem LateralTheory.DivDb.FinPolyPf.FinPoly_of : FinPoly := by sorry

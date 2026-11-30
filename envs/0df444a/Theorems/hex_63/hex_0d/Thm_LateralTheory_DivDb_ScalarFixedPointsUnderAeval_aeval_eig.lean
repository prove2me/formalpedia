-- Prove2me | Theorems.hex_63.hex_0d.Thm_LateralTheory_DivDb_ScalarFixedPointsUnderAeval_aeval_eig
-- name    : LateralTheory.DivDb.ScalarFixedPointsUnderAeval.aeval_eig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:53:13.770468+00:00
-- url     : https://prove2.me/theorems/630df937-1d1e-5bf0-9e76-2cb389453f85
-- title:
--   Scalar Fixed Points Under Aeval: aeval eig
-- statement:
--   The Scalar Fixed Points Under Aeval construction uses the aeval eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FixScalOf.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FixScalOf.lean#L18-L20

import Definitions.hex_9e.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_CycleCountPf
import Definitions.hex_34.hex_7d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalEig
import Definitions.hex_7f.hex_7e.Def_Development_EtaleCohomology_DivisorCycles_FixScalOf
import Theorems.hex_4e.hex_68.Thm_UpperTheory_Reformulated_B_Qp10_aeval_eig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ScalarFixedPointsUnderAeval
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}

theorem LateralTheory.DivDb.ScalarFixedPointsUnderAeval.aeval_eig (y : Mat C N) (μ : C) (v : Fin N → C) (hv : y *ᵥ v = μ • v) (Q : C[X]) :
    aeval y Q *ᵥ v = Q.eval μ • v := by sorry

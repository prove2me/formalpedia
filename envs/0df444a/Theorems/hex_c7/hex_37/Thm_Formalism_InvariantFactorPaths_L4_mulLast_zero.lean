-- Prove2me | Theorems.hex_c7.hex_37.Thm_Formalism_InvariantFactorPaths_L4_mulLast_zero
-- name    : Formalism.InvariantFactorPaths.L4.mulLast_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:41:22.056939+00:00
-- url     : https://prove2.me/theorems/c737055f-7946-4005-b6fe-1fe48f71dddf
-- title:
--   L4: mul Last zero
-- statement:
--   The L4 construction uses the mul Last zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/MulEarlyLettersHolds.lean#L345-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/MulEarlyLettersHolds.lean#L345-L397

import Definitions.hex_98.hex_cb.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementB
import Definitions.hex_a1.hex_79.Def_Formalism_PolynomialDimension_MultinomialDepth_PartnerM
import Definitions.hex_61.hex_38.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_MulEarlyLettersHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM.M MvPolynomial Finset Formalism.CountingSumsFrames
variable (p : ℕ) [Fact p.Prime] {K r : ℕ} [NeZero r] (LL : Letters (K + 1)) (j : ℕ) (M : WithTop ℤ)

theorem Formalism.InvariantFactorPaths.L4.mulLast_zero (hj : K + 1 ≤ j) (hv : LL.vec (Fin.last K) = true)
    (g : MvPolynomial (Fin (K + 1) × Fin r) ℚ_[p]) (hg : X (Fin.last K, (0 : Fin r)) * g ∈ YCond p LL j M) :
    g ∈ YCond p LL j (M + ((-1 : ℤ) : WithTop ℤ)) := by sorry

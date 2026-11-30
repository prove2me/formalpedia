-- Prove2me | Theorems.hex_c9.hex_4f.Thm_Formalism_InvariantFactorPaths_L4_dpow_int
-- name    : Formalism.InvariantFactorPaths.L4.dpow_int
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T03:59:36.255502+00:00
-- url     : https://prove2.me/theorems/c94f0181-f3c4-4204-95fe-dba855c3f257
-- title:
--   L4: dpow int
-- statement:
--   The L4 construction uses the dpow int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/MulEarlyLettersModP.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/FockResolutionOnto/FockMonomialProofs/MulEarlyLettersModP.lean#L115-L118

import Definitions.hex_eb.hex_ba.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementE
import Definitions.hex_3d.hex_85.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_FiltrationBotHolds
import Definitions.hex_c5.hex_1f.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_ResInto
import Definitions.hex_fb.hex_ac.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_MulEarlyLettersModP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames MvPolynomial Finset
variable (p : ℕ) [Fact p.Prime] {N r : ℕ} [NeZero r] (LL : Letters N) (j : ℕ)

theorem Formalism.InvariantFactorPaths.L4.dpow_int (c : Fin r) (hc : c ≠ 0) (k : ℕ) (h : MvPolynomial (Fin N × Fin r) ℚ_[p])
    (hh : h ∈ IntPol p (Fin N × Fin r)) : dpow p LL j c k h ∈ IntPol p (Fin N × Fin r) := by sorry

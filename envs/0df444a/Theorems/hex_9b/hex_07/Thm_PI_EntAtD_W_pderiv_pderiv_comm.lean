-- Prove2me | Theorems.hex_9b.hex_07.Thm_PI_EntAtD_W_pderiv_pderiv_comm
-- name    : PI.EntAtD.W.pderiv_pderiv_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:43:38.188126+00:00
-- url     : https://prove2.me/theorems/9b070f9d-9dbb-51a5-bcf5-4a627d0faf7c
-- title:
--   W: pderiv pderiv comm
-- statement:
--   The W construction uses the pderiv pderiv comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapComm.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapComm.lean#L13-L25

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_34.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_LapComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD

theorem PI.EntAtD.W.pderiv_pderiv_comm {σ R : Type} [CommRing R] (v w : σ) (f : MvPolynomial σ R) :
    MvPolynomial.pderiv v (MvPolynomial.pderiv w f) = MvPolynomial.pderiv w (MvPolynomial.pderiv v f) := by sorry

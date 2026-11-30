-- Prove2me | Theorems.hex_d7.hex_6e.Thm_PI_UnitaryGroupMassFormula_GsFr_key_alg
-- name    : PI.UnitaryGroupMassFormula.GsFr.key_alg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:01:09.121245+00:00
-- url     : https://prove2.me/theorems/d76ebfce-3469-4fc5-a234-3eddd4c498eb
-- title:
--   Gs Fr: key alg
-- statement:
--   The Gs Fr construction uses the key alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HermBvecEI.lean#L170-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HermBvecEI.lean#L170-L184

import Definitions.hex_e0.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_MemXspIff
import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}

theorem PI.UnitaryGroupMassFormula.GsFr.key_alg {U' Zt Z Vm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hU'adj : U' * U'.adjugate = 1)
    (hadj : Zt.adjugate = U'.adjugate * (Z.adjugate * Vmᴴ)) (hV : Vm ∈ C2.UTset (r + 1)) (c : Fin (r + 1)) :
    ∑ b, U' c b * Zt.adjugate b (Fin.last r) = Z.adjugate c (Fin.last r) := by sorry

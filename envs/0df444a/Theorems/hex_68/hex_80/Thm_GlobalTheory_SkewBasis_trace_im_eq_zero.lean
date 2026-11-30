-- Prove2me | Theorems.hex_68.hex_80.Thm_GlobalTheory_SkewBasis_trace_im_eq_zero
-- name    : GlobalTheory.SkewBasis.trace_im_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:58:55.357575+00:00
-- url     : https://prove2.me/theorems/68800784-3756-571b-a4fb-0c0943d57a34
-- title:
--   Skew Basis: trace im eq zero
-- statement:
--   The Skew Basis construction uses the trace im eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSkewOrthonormalBasisAdaptedFiltration.lean#L180-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSkewOrthonormalBasisAdaptedFiltration.lean#L180-L200

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
import Definitions.hex_03.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewOrthonormalBasisAdaptedFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.SkewBasis
open GlobalTheory.RadicalAlg Formalism.REAL

theorem GlobalTheory.SkewBasis.trace_im_eq_zero {n : ℕ} (ε : Fin n → Bool) {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : negAdj ε X = X) (hY : negAdj ε Y = Y) : ((X * Yᴴ).trace).im = 0 := by sorry

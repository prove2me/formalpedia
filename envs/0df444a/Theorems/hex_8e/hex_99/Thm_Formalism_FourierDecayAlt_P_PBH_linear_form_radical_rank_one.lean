-- Prove2me | Theorems.hex_8e.hex_99.Thm_Formalism_FourierDecayAlt_P_PBH_linear_form_radical_rank_one
-- name    : Formalism.FourierDecayAlt.P.PBH.linear_form_radical_rank_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:05:40.653662+00:00
-- url     : https://prove2.me/theorems/8e99edbb-086d-5110-995c-02c701920c5e
-- title:
--   PBH: linear form radical rank one
-- statement:
--   The PBH construction uses the linear form radical rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L212-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L212-L224

import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
open Dx2.Split

theorem Formalism.FourierDecayAlt.P.PBH.linear_form_radical_rank_one (y : U.RC k 1 ρ) (z : Fin (2 * (1 + ρ) + k + 1) → ℂ) (hz : inWb k (1 + ρ) z) :
    ell k (1 + ρ) z (U.Rn k 1 ρ y) =
      if hρ : 0 < ρ then -Matrix.vecMul (star (cy y)) (Hpk k ρ) ⟨0, by omega⟩
      else -(Matrix.vecMul (star (cy y)) (Hpk k ρ) ⬝ᵥ U.lowV k 1 ρ z) := by sorry

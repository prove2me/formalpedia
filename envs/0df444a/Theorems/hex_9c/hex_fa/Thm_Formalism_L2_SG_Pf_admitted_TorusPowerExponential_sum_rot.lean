-- Prove2me | Theorems.hex_9c.hex_fa.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_sum_rot
-- name    : Formalism.L2.SG.Pf.admitted.TorusPowerExponential.sum_rot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:40:02.601233+00:00
-- url     : https://prove2.me/theorems/9cfae963-fcf7-5eec-9acd-a4826cbbffb1
-- title:
--   Torus Power Exponential: sum rot
-- statement:
--   The Torus Power Exponential construction uses the sum rot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/AdmissibleCasimirScalars/SmoothGeneratorAverages/GenApplyEqZero.lean#L309-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/AdmissibleCasimirScalars/SmoothGeneratorAverages/GenApplyEqZero.lean#L309-L312

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_06.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_GenApplyEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
open Formalism.L2.SG.Pf.admitted.TorusPowerExponential
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
omit [InnerProductSpace ℂ H]

theorem Formalism.L2.SG.Pf.admitted.TorusPowerExponential.sum_rot {ι : Type} [Fintype ι] (F : ι → ι → ι → H) :
    ∑ p, ∑ r, ∑ q, F p r q = ∑ r, ∑ q, ∑ p, F p r q := by sorry

-- Prove2me | Theorems.hex_da.hex_44.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_gen_apply
-- name    : Formalism.L2.SG.Pf.admitted.TorusPowerExponential.gen_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:41:36.35905+00:00
-- url     : https://prove2.me/theorems/da44495a-a2ee-4234-bfbe-6467ec527f08
-- title:
--   Torus Power Exponential: gen apply
-- statement:
--   The Torus Power Exponential construction uses the gen apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/AdmissibleCasimirScalars/SmoothGeneratorAverages/GenApplyEqZero.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/AdmissibleCasimirScalars/SmoothGeneratorAverages/GenApplyEqZero.lean#L20-L35

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_06.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_GenApplyEqZero
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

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

theorem Formalism.L2.SG.Pf.admitted.TorusPowerExponential.gen_apply (ε : Fin n → Bool) (p : Fin n × Fin n) (x y : Fin n) :
    gen ε p x y =
      if p.1 = p.2 then (if p.1 = x ∧ p.1 = y then Complex.I else 0)
      else if p.1 < p.2 then
        (if p.1 = x ∧ p.2 = y then 1 else 0) - (sg ε p : ℂ) * (if p.2 = x ∧ p.1 = y then 1 else 0)
      else Complex.I * ((if p.2 = x ∧ p.1 = y then 1 else 0) + (sg ε p : ℂ) * (if p.1 = x ∧ p.2 = y then 1 else 0)) := by sorry

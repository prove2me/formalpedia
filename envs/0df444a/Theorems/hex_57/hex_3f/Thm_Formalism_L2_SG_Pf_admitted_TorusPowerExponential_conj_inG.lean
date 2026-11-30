-- Prove2me | Theorems.hex_57.hex_3f.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_conj_inG
-- name    : Formalism.L2.SG.Pf.admitted.TorusPowerExponential.conj_inG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:34:50.442752+00:00
-- url     : https://prove2.me/theorems/573fe0a2-927e-598b-9e3c-418c2300a07d
-- title:
--   Torus Power Exponential: conj in G
-- statement:
--   The Torus Power Exponential construction uses the conj in G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/AdmissibleCasimirScalars/SmoothGeneratorAverages/GenApplyEqZero.lean#L136-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/AdmissibleCasimirScalars/SmoothGeneratorAverages/GenApplyEqZero.lean#L136-L157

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

theorem Formalism.L2.SG.Pf.admitted.TorusPowerExponential.conj_inG {ε : Fin n → Bool} (g : UJ ε) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) :
    inG ε (umat g * X * umat g⁻¹) := by sorry

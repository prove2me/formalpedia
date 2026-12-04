-- Prove2me | Theorems.hex_54.hex_a9.Thm_Formalism_L2_S_Pv_AmpOrbCoef_muS_conc
-- name    : Formalism.L2.S.Pv.AmpOrbCoef.muS_conc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:58:29.307225+00:00
-- url     : https://prove2.me/theorems/54a93fcb-84b7-5325-bcd2-66358dd3c7cb
-- title:
--   Amp Orb Coef: mu S conc
-- statement:
--   The Amp Orb Coef construction uses the mu S conc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/AmpOrbCoef.lean#L39-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/AmpOrbCoef.lean#L39-L55

import Definitions.hex_0a.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZFinal
import Definitions.hex_a1.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbClosed
import Definitions.hex_1e.hex_b1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpTrans
import Definitions.hex_3b.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HzOfInWb
import Definitions.hex_b0.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpOrbCoef
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.AmpOrbCoef
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.AmpOrbPf

theorem Formalism.L2.S.Pv.AmpOrbCoef.muS_conc {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {μW μN : Measure (Mt k r)} [SigmaFinite μW] [SigmaFinite μN]
    (hW : ∀ᵐ x ∂μW, Matrix.of x ∈ UWset k r z) (hN : ∀ᵐ x ∂μN, Matrix.of x ∈ Nset k r) :
    muS μW μN {x | Matrix.of x ∉ UH (Hpk k r)} = 0 := by sorry

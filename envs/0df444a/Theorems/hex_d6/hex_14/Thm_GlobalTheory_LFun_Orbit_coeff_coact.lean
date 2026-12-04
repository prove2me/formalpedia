-- Prove2me | Theorems.hex_d6.hex_14.Thm_GlobalTheory_LFun_Orbit_coeff_coact
-- name    : GlobalTheory.LFun.Orbit.coeff_coact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:27:29.429467+00:00
-- url     : https://prove2.me/theorems/d614ca91-a36c-5ac1-8f5c-0a0f189b0d14
-- title:
--   Orbit: coeff coact
-- statement:
--   The Orbit construction uses the coeff coact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeylConjugateOfUnitarySatakeDiagDoubleCosets.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeylConjugateOfUnitarySatakeDiagDoubleCosets.lean#L62-L70

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_d1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricFunctionInverseInvariant
import Definitions.hex_6e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeylConjugateOfUnitarySatakeDiagDoubleCosets
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_17.hex_78.Thm_GlobalTheory_InertThetaCompare_mono_injective
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.Orbit
open GlobalTheory.InertThetaCompare (mono mono_injective)
open GlobalTheory.LGrp (WeylConjU)
variable {m : ℕ}

theorem GlobalTheory.LFun.Orbit.coeff_coact {c : (Fin m → ℤ) →₀ ℂ} {w : Sgn m} (h : ∀ γ, ev c (act w γ) = ev c γ) (a : Fin m → ℤ) :
    c (coact w a) = c a := by sorry

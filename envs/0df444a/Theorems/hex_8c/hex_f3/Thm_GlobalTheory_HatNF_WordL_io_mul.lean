-- Prove2me | Theorems.hex_8c.hex_f3.Thm_GlobalTheory_HatNF_WordL_io_mul
-- name    : GlobalTheory.HatNF.WordL.io_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:59:49.777896+00:00
-- url     : https://prove2.me/theorems/8cf30112-421f-5e25-a9c3-e624b3fb90a3
-- title:
--   Word L: io mul
-- statement:
--   The Word L construction uses the io mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordLDecompositionNfSpan.lean#L66-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordLDecompositionNfSpan.lean#L66-L66

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_c8.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameStartConstantsNormalFormEmptyWordStatement
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_e6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordLDecompositionNfSpan
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_Fr10_io_mul
import Theorems.hex_b4.hex_5f.Thm_Formalism_FourierDecayAlt_P_Fr3_io_mul
import Theorems.hex_72.hex_e3.Thm_Formalism_FourierDecayAlt_P_Fr5_io_mul
import Theorems.hex_8f.hex_ae.Thm_Formalism_FourierDecayAlt_P_Fr6_io_mul
import Theorems.hex_01.hex_c5.Thm_Formalism_FourierDecayAlt_P_Fr7_io_mul
import Theorems.hex_d6.hex_3d.Thm_Formalism_FourierDecayAlt_P_Fr8_io_mul
import Theorems.hex_24.hex_c8.Thm_Formalism_FourierDecayAlt_P_Wd11_io_mul
import Theorems.hex_b6.hex_42.Thm_Formalism_FourierDecayAlt_P_Wd6_io_mul
import Theorems.hex_74.hex_d5.Thm_Formalism_FourierDecayAlt_P_Wd8_io_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.WordL
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {S : Type} [Fintype S] [DecidableEq S]

theorem GlobalTheory.HatNF.WordL.io_mul (a b : A) : (io (a * b) : SlopeTestRemainingChoices S A) = io a * io b := by sorry

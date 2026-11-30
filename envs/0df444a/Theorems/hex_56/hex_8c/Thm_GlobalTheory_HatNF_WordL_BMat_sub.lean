-- Prove2me | Theorems.hex_56.hex_8c.Thm_GlobalTheory_HatNF_WordL_BMat_sub
-- name    : GlobalTheory.HatNF.WordL.BMat.sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:02:34.47974+00:00
-- url     : https://prove2.me/theorems/568c6970-c186-5c12-b260-611c41eba1ac
-- title:
--   BMat: sub
-- statement:
--   The BMat construction uses the sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordLDecompositionNfSpan.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WordLDecompositionNfSpan.lean#L52-L53

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_c8.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameStartConstantsNormalFormEmptyWordStatement
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_e6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WordLDecompositionNfSpan
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub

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

theorem GlobalTheory.HatNF.WordL.BMat.sub {d : Q.NFData P A} {E F : SlopeTestRemainingChoices S A} (hE : BMat d E) (hF : BMat d F) : BMat d (E - F) := by sorry

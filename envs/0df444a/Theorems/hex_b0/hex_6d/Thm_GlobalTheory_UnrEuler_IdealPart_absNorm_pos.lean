-- Prove2me | Theorems.hex_b0.hex_6d.Thm_GlobalTheory_UnrEuler_IdealPart_absNorm_pos
-- name    : GlobalTheory.UnrEuler.IdealPart.absNorm_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:17.852293+00:00
-- url     : https://prove2.me/theorems/b06df9eb-e639-5da6-86b2-a72b1313c8c2
-- title:
--   Ideal Part: abs Norm pos
-- statement:
--   The Ideal Part construction uses the abs Norm pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateGroupPointsInjectiveMul.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateGroupPointsInjectiveMul.lean#L24-L28

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_9c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateGroupPointsInjectiveMul
import Theorems.hex_79.hex_e6.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_absNorm_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open GlobalTheory GlobalTheory.UnrEuler GlobalTheory.UnrEuler.IdealPart

theorem GlobalTheory.UnrEuler.IdealPart.absNorm_pos {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by sorry

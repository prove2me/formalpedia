-- Prove2me | Theorems.hex_4a.hex_1a.Thm_GlobalTheory_UPel_HT_LieProj_aeval_mul_of_mul_eq
-- name    : GlobalTheory.UPel.HT.LieProj.aeval_mul_of_mul_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:17:10.951824+00:00
-- url     : https://prove2.me/theorems/4a1a8b6d-5c84-5102-9848-43fe894b937b
-- title:
--   Lie Proj: aeval mul of mul eq
-- statement:
--   The Lie Proj construction uses the aeval mul of mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieRepresentationSpectralProjectors.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieRepresentationSpectralProjectors.lean#L11-L22

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_71.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRepresentationSpectralProjectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieProj

theorem GlobalTheory.UPel.HT.LieProj.aeval_mul_of_mul_eq {g : ℕ} {T P : Matrix (Fin g) (Fin g) ℂ} {r : ℂ} (h : T * P = r • P) (q : ℂ[X]) :
    aeval T q * P = q.eval r • P := by sorry

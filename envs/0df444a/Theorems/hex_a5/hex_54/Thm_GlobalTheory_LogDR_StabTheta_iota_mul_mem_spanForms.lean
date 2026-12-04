-- Prove2me | Theorems.hex_a5.hex_54.Thm_GlobalTheory_LogDR_StabTheta_iota_mul_mem_spanForms
-- name    : GlobalTheory.LogDR.StabTheta.iota_mul_mem_spanForms
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:53:34.578495+00:00
-- url     : https://prove2.me/theorems/a554f3ad-a4cd-570c-b9d5-82b3342484aa
-- title:
--   Stab Theta: iota mul mem span Forms
-- statement:
--   The Stab Theta construction uses the iota mul mem span Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerContractionChartForms.lean#L22-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EulerContractionChartForms.lean#L22-L40

import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_55.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EulerContractionChartForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.LogDR GlobalTheory.LogDR.StabTheta
variable {K : Type} [Field K]

theorem GlobalTheory.LogDR.StabTheta.iota_mul_mem_spanForms (M : Set K) (H : Set Ω[K⁄ℤ]) (q : ℕ) (w : Ω[K⁄ℤ]) (hw : w ∈ H)
    {η : abelian₂ K} (hη : η ∈ spanForms M H q) :
    ExteriorAlgebra.ι K w * η ∈ spanForms M H (q + 1) := by sorry

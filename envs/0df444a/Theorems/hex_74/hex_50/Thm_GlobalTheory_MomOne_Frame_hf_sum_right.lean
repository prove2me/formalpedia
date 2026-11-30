-- Prove2me | Theorems.hex_74.hex_50.Thm_GlobalTheory_MomOne_Frame_hf_sum_right
-- name    : GlobalTheory.MomOne.Frame.hf_sum_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:00:57.141165+00:00
-- url     : https://prove2.me/theorems/7450164d-0494-417f-95ad-5aabf4230660
-- title:
--   Frame: hf sum right
-- statement:
--   The Frame construction uses the hf sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HeisenbergOperatorsOrthogonalFrameCoords.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HeisenbergOperatorsOrthogonalFrameCoords.lean#L21-L28

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_30.hex_21.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HeisenbergOperatorsOrthogonalFrameCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Frame
variable {g : ℕ}

theorem GlobalTheory.MomOne.Frame.hf_sum_right {ι : Type} [Fintype ι] (Hm : Matrix (Fin g) (Fin g) ℂ) (z : ι → ℂ) (x : ι → Fin g → ℂ)
    (w : Fin g → ℂ) : hf Hm w (∑ i, z i • x i) = ∑ i, conj (z i) * hf Hm w (x i) := by sorry

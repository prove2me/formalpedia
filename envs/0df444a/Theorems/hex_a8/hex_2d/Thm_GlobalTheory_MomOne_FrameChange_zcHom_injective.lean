-- Prove2me | Theorems.hex_a8.hex_2d.Thm_GlobalTheory_MomOne_FrameChange_zcHom_injective
-- name    : GlobalTheory.MomOne.FrameChange.zcHom_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:00:51.560553+00:00
-- url     : https://prove2.me/theorems/a82d9b0a-6ee9-42e7-849d-e66f360e826f
-- title:
--   Frame Change: zc Hom injective
-- statement:
--   The Frame Change construction uses the zc Hom injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPadicIntFrameChangeEtaleBasis.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPadicIntFrameChangeEtaleBasis.lean#L55-L56

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_df.hex_78.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPadicIntFrameChangeEtaleBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators ComplexOrder
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FrameChange
variable {g : ℕ}

theorem GlobalTheory.MomOne.FrameChange.zcHom_injective (q : ℕ) [Fact q.Prime] : Function.Injective (zcHom q) := by sorry

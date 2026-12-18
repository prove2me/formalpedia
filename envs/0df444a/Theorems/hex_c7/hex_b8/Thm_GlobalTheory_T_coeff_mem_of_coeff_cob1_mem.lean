-- Prove2me | Theorems.hex_c7.hex_b8.Thm_GlobalTheory_T_coeff_mem_of_coeff_cob1_mem
-- name    : GlobalTheory.T.coeff_mem_of_coeff_cob1_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:54:45.926645+00:00
-- url     : https://prove2.me/theorems/c7b8efca-8a99-502f-b136-b52b6479fb4a
-- title:
--   T: coeff mem of coeff cob1 mem
-- statement:
--   The T construction uses the coeff mem of coeff cob1 mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffMemIdealOfFormalGroupCoboundaryOneCoeffMemAStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffMemIdealOfFormalGroupCoboundaryOneCoeffMemAStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemIdealOfFormalGroupCoboundaryOneCoeffMemA
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_91.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemIdealOfFormalGroupCoboundaryOneCoeffMemAStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_mem_of_coeff_cob1_mem : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d), ∀ I : Ideal O, (p : O) ∈ I → ∀ s : MvPowerSeries (Fin d) O, (∀ α, coeff α (cob1 c.μ s) ∈ I) → ∀ α, coeff α s ∈ I := by sorry

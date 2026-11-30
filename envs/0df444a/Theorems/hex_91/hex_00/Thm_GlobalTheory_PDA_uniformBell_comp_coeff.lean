-- Prove2me | Theorems.hex_91.hex_00.Thm_GlobalTheory_PDA_uniformBell_comp_coeff
-- name    : GlobalTheory.PDA.uniformBell_comp_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:10:19.41525+00:00
-- url     : https://prove2.me/theorems/91004b9a-33c3-5bff-82d4-d6739cff252d
-- title:
--   PDA: uniform Bell comp coeff
-- statement:
--   The PDA construction uses the uniform Bell comp coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersDividedPowerPolyAlgebraAugIde.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersDividedPowerPolyAlgebraAugIde.lean#L12-L26

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_66.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdealStatement
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_f0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersDividedPowerPolyAlgebraAugIde
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open GlobalTheory GlobalTheory.PDA

theorem GlobalTheory.PDA.uniformBell_comp_coeff (m : ℕ) {n N : ℕ} (hn : n ≠ 0) (hN : N ≠ 0) :
    n.uniformBell N ^ m * m.uniformBell (n * N) = m.uniformBell n * (m * n).uniformBell N := by sorry

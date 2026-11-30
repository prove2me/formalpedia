-- Prove2me | Theorems.hex_91.hex_5f.Thm_GlobalTheory_Hk_isZeroAt_sum
-- name    : GlobalTheory.Hk.isZeroAt_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:50:07.011068+00:00
-- url     : https://prove2.me/theorems/915ff5ec-923b-504e-b10b-701e26921107
-- title:
--   Hk: is Zero At sum
-- statement:
--   The Hk construction uses the is Zero At sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTOperatorExplicitCuspForm.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTOperatorExplicitCuspForm.lean#L19-L25

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormGamma1InterGamma0SlashRatIsZeroAtStatement
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MdifferentiableHeckeOperatorsExplicitStatement
import Definitions.hex_3d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTSlashInvariantStatement
import Definitions.hex_01.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitEqSumSlashStatement
import Definitions.hex_aa.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowSmulHeckeVOperatorExplicitEqSlashDiagStatement
import Definitions.hex_a1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitCuspForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.isZeroAt_sum {c : OnePoint ℝ} {k : ℤ} {ι : Type} (s : Finset ι) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, c.IsZeroAt (F i) k) : c.IsZeroAt (∑ i ∈ s, F i) k := by sorry

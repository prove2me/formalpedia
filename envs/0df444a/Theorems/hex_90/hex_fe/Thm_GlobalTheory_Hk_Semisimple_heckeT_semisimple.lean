-- Prove2me | Theorems.hex_90.hex_fe.Thm_GlobalTheory_Hk_Semisimple_heckeT_semisimple
-- name    : GlobalTheory.Hk.Semisimple.heckeT_semisimple
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:20:40.525138+00:00
-- url     : https://prove2.me/theorems/90fee0ef-feb5-50e4-aeb8-d3a64b9d5b2d
-- title:
--   Semisimple: hecke T semisimple
-- statement:
--   The Semisimple construction uses the hecke T semisimple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTOperatorExplicitSemisimpleCuspForms.lean#L120-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTOperatorExplicitSemisimpleCuspForms.lean#L120-L136

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamondStatement
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCuspFormGamma1InterGamma0Statement
import Definitions.hex_05.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumDiamondOperatorUnitaryStatement
import Definitions.hex_87.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumSelfPosGamma1InterGammaStatement
import Definitions.hex_7e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumSesquilinearHermitianStatement
import Definitions.hex_56.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumHeckeTAdjointStatement
import Definitions.hex_dd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitCuspFormStatement
import Definitions.hex_9a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitSemisimpleCuspForms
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
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.Semisimple

theorem GlobalTheory.Hk.Semisimple.heckeT_semisimple : ∀ (N l q : ℕ) (k : ℤ) (σ : SL(2, ℤ)) (c : ℂ) (n : ℕ), 0 < N → 0 < l → q.Prime → ¬ q ∣ N * l → GlobalTheory.Hk.IsDia N l q σ → ∀ f : CuspForm (GlobalTheory.Hk.lev N l) k, (fun h => GlobalTheory.Hk.heckeT k q σ h - c • h)^[n] ⇑f = 0 → GlobalTheory.Hk.heckeT k q σ ⇑f = c • ⇑f := by sorry

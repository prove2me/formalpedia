-- Prove2me | Theorems.hex_b5.hex_fe.Thm_GlobalTheory_Hk_CommTD_mem_lev
-- name    : GlobalTheory.Hk.CommTD.mem_lev
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:08:12.201254+00:00
-- url     : https://prove2.me/theorems/b5fea953-80f2-51f6-8f4b-9a2c1f1f8aaa
-- title:
--   Comm TD: mem lev
-- statement:
--   The Comm TD construction uses the mem lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorCommutesDiamond.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorCommutesDiamond.lean#L76-L84

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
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
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.CommTD

theorem GlobalTheory.Hk.CommTD.mem_lev {N l : ℕ} (γ : SL(2, ℤ)) (h10 : ((γ 1 0 : ℤ) : ZMod (N * l)) = 0)
    (h00 : ((γ 0 0 : ℤ) : ZMod N) = 1) : γ ∈ lev N l := by sorry

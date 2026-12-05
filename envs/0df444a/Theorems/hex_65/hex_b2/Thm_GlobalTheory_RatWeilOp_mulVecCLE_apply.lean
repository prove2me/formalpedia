-- Prove2me | Theorems.hex_65.hex_b2.Thm_GlobalTheory_RatWeilOp_mulVecCLE_apply
-- name    : GlobalTheory.RatWeilOp.mulVecCLE_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:54:32.000712+00:00
-- url     : https://prove2.me/theorems/65b2ac91-3f82-54d6-ab23-b1487490fce5
-- title:
--   Rat Weil Op: mul Vec CLE apply
-- statement:
--   The Rat Weil Op construction uses the mul Vec CLE apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasRationalWeilOperatorLeviBlock.lean#L99-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasRationalWeilOperatorLeviBlock.lean#L99-L100

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_3a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasRationalWeilOperatorLeviBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.RatWeilOp
variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.RatWeilOp.mulVecCLE_apply (M N : Matrix κ κ (mixedEmbedding.mixedSpace F)) (h1 : M * N = 1) (h2 : N * M = 1) (x) :
    mulVecCLE M N h1 h2 x = M *ᵥ x := by sorry

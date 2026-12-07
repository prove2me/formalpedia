-- Prove2me | Theorems.hex_6b.hex_4a.Thm_GlobalTheory_SplitCoord_GramAt_col_mid
-- name    : GlobalTheory.SplitCoord.GramAt.col_mid
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:35:12.392212+00:00
-- url     : https://prove2.me/theorems/6b4ad910-3fb5-528c-bcf2-dda70944ea9c
-- title:
--   Gram At: col mid
-- statement:
--   The Gram At construction uses the col mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitBasisGramLocalForm.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitBasisGramLocalForm.lean#L26-L28

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_40.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisGramLocalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.SplitCoord GlobalTheory.SplitCoord.GramAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.SplitCoord.GramAt.col_mid {n m : ℕ} (ι : Matrix (Fin n) (Fin m) E) (j : Fin m) :
    (fun r => ι r j) = ι *ᵥ Pi.single j 1 := by sorry

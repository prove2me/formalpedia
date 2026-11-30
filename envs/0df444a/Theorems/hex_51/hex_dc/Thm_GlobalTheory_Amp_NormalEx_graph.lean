-- Prove2me | Theorems.hex_51.hex_dc.Thm_GlobalTheory_Amp_NormalEx_graph
-- name    : GlobalTheory.Amp.NormalEx.graph
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:17:05.517075+00:00
-- url     : https://prove2.me/theorems/51dc845a-1f55-5dcb-a68c-4dc9c4ac9f1c
-- title:
--   Normal Ex: graph
-- statement:
--   The Normal Ex construction uses the graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRadicalNormalFormPairOfFlags.lean#L165-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRadicalNormalFormPairOfFlags.lean#L165-L205

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRadicalNormalFormPairOfFlags
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.Rad
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormalEx
variable {k r : ℕ}

theorem GlobalTheory.Amp.NormalEx.graph (v : Fin r → Fin (2 * r + k + 1) → ℂ) (hiso : ∀ a b, herm (Hpk k r) (v a) (v b) = 0)
    (hs : ∀ a b, v b (esI k r a) = if a = b then 1 else 0) :
    ∃ q : PPar k r, (∀ b, pOf k r q *ᵥ v b = bvec (esI k r b)) ∧
      ∀ z, inWb k r z → (∀ b, herm (Hpk k r) z (v b) = 0) → pOf k r q *ᵥ z = z := by sorry

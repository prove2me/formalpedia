-- Prove2me | Theorems.hex_6e.hex_c9.Thm_GlobalTheory_Eis_Conv_Bdd_mul
-- name    : GlobalTheory.Eis.Conv.Bdd.mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:14:01.467124+00:00
-- url     : https://prove2.me/theorems/6ec9b75b-03cd-50bd-81fe-b6c3d323ee5d
-- title:
--   Bdd: mul
-- statement:
--   The Bdd construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L134-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OneMemEntries.lean#L134-L135

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {Q X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem GlobalTheory.Eis.Conv.Bdd.mul [Mul X] [ContinuousMul X] {f g : Q → X} (h : Bdd f) (h' : Bdd g) : Bdd fun q => f q * g q := by sorry

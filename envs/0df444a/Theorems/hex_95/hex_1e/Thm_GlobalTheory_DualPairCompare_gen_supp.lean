-- Prove2me | Theorems.hex_95.hex_1e.Thm_GlobalTheory_DualPairCompare_gen_supp
-- name    : GlobalTheory.DualPairCompare.gen_supp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:55:45.995129+00:00
-- url     : https://prove2.me/theorems/951e9d21-0014-5d67-b228-03782b68c486
-- title:
--   Dual Pair Compare: gen supp
-- statement:
--   The Dual Pair Compare construction uses the gen supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/StdCharIffInt.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/StdCharIffInt.lean#L31-L36

import Mathlib
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_5c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_StdCharIffInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {R : Type} [CommRing R] {a b : ℕ}

theorem GlobalTheory.DualPairCompare.gen_supp (f : R) (g : Matrix (Fin a) (Fin a) R) :
    (∀ i j, f * (g - 1) i j = (g - 1) i j) ↔ (1 - f) • g = (1 - f) • (1 : Matrix (Fin a) (Fin a) R) := by sorry

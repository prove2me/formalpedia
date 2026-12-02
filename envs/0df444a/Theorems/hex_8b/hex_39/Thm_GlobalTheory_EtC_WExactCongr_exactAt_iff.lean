-- Prove2me | Theorems.hex_8b.hex_39.Thm_GlobalTheory_EtC_WExactCongr_exactAt_iff
-- name    : GlobalTheory.EtC.WExactCongr.exactAt_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:25:21.118156+00:00
-- url     : https://prove2.me/theorems/8b39d373-75c5-50c2-a800-cbf9957a8cf9
-- title:
--   WExact Congr: exact At iff
-- statement:
--   The WExact Congr construction uses the exact At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WExactCongr.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WExactCongr.lean#L11-L18

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_67.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WExactCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.WExactCongr
variable {T : Type 1} [Category.{0} T]

theorem GlobalTheory.EtC.WExactCongr.exactAt_iff {N M : T ⥤ AddCommGrpCat.{1}} (ε : N ⟶ M) {X : CosimplicialObject T}
    (hX : ∀ k, IsIso (ε.app (X.obj k))) (n : ℕ) :
    ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{1}).obj (X ⋙ N)).ExactAt (n + 1) ↔
    ((AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{1}).obj (X ⋙ M)).ExactAt (n + 1) := by sorry

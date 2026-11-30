-- Prove2me | Theorems.hex_9b.hex_69.Thm_P2M_GlobalTheory_ArchConj_cj_isDiff__ffab060a64a2
-- name    : P2M_GlobalTheory_ArchConj_cj_isDiff__ffab060a64a2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:42:34.603337+00:00
-- url     : https://prove2.me/theorems/9b691f73-c745-4a35-b2b8-a4eca4eed416
-- title:
--   P2 M Global Theory Arch Conj cj is Diff  ffab060a64a2: P2 M Global Theory Arch Conj cj is Diff  ffab060a64a2
-- statement:
--   The P2 M Global Theory Arch Conj cj is Diff  ffab060a64a2 construction uses the P2 M Global Theory Arch Conj cj is Diff  ffab060a64a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FderivStarStarZero.lean#L34-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FderivStarStarZero.lean#L34-L63

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_80.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FderivStarStarZero
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchConj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt.Arch GlobalTheory.IndefiniteRowSideFullHecke.L2SquaredNorms
open GlobalTheory.ArchMetricCompare
attribute [local instance] Over.cartesianMonoidalCategory
variable {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A'] {ψ : A'.left ⟶ A.left} (h : IsGrpPullback A' A cj ψ)
variable {X : Scheme.{0}} {L : LB X} {φ : A.left ⟶ X} {g : ℕ} (u : HolUnif A (L.pull φ) g)

theorem P2M_GlobalTheory_ArchConj_cj_isDiff__ffab060a64a2 {t : epsR ℂ ⟶ A} {t' : epsR ℂ ⟶ A'}
    (e : t'.left ≫ ψ = spMap (dualMap (starRingEnd ℂ)) ≫ t.left) {w : Fin g → ℂ} (hd : u.IsDiff w t) :
    (cjUnif h u).IsDiff (star w) t' := by sorry

alias «GlobalTheory».«ArchConj».«cj_isDiff'» := P2M_GlobalTheory_ArchConj_cj_isDiff__ffab060a64a2

-- Prove2me | Theorems.hex_d4.hex_43.Thm_GlobalTheory_TruncDiag_injective_of_span
-- name    : GlobalTheory.TruncDiag.injective_of_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:50:33.639669+00:00
-- url     : https://prove2.me/theorems/d44376d5-a91d-4a79-80b7-5a41a75da7ee
-- title:
--   Trunc Diag: injective of span
-- statement:
--   The Trunc Diag construction uses the injective of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfSpan.lean#L143-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InjectiveOfSpan.lean#L143-L156

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
import Definitions.hex_94.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRescaleEigenSeriesZero
import Definitions.hex_bf.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.SenLines GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen TensorProduct
open GlobalTheory GlobalTheory.TruncDiag

theorem GlobalTheory.TruncDiag.injective_of_span {F Q W ι : Type} [Field F] [AddCommGroup Q] [Module F Q] [AddCommGroup W] [Module F W]
    [Fintype ι] (hW : Module.finrank F W = Fintype.card ι) (Ψ : Q →ₗ[F] W) (g : ι → Q)
    (hg : Submodule.span F (Set.range g) = ⊤) (hΨ : Function.Surjective Ψ) : Function.Injective Ψ := by sorry

-- Prove2me | Theorems.hex_c5.hex_08.Thm_P2M_GlobalTheory_RegType_series_prod__2e181388e61f
-- name    : P2M_GlobalTheory_RegType_series_prod__2e181388e61f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:12:46.262686+00:00
-- url     : https://prove2.me/theorems/c50810f6-c56f-540d-ac8b-37d52becc1db
-- title:
--   P2 M Global Theory Reg Type series prod  2e181388e61f: P2 M Global Theory Reg Type series prod  2e181388e61f
-- statement:
--   The P2 M Global Theory Reg Type series prod  2e181388e61f construction uses the P2 M Global Theory Reg Type series prod  2e181388e61f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfIsSubquotient.lean#L298-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfIsSubquotient.lean#L298-L348

import Mathlib
import Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelOfIsCuspOf
import Definitions.hex_04.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesIdempotentMulOfMapsToParabolicInduction
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_d4.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroSupercuspidalCuspidalModule
import Definitions.hex_c2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationUnitsMapEqOne
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_ad.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfIsSubquotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RegType
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp GlobalTheory.SerSys GlobalTheory.SerSys.Prod Formalism.MainNotions.ArithmeticCylinders TensorProduct GlobalTheory.GLq.Opp MonoidAlgebra
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
open GlobalTheory.SmGL GlobalTheory.PRep

theorem P2M_GlobalTheory_RegType_series_prod__2e181388e61f (S : Sys g) {a b : ℕ} {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] (σ : Representation ℂ (GL (Fin a) ℚ_[g]) W) (ρ : Representation ℂ (GL (Fin b) ℚ_[g]) W')
    (F : (ZMod g)[X]) (hF : Has S (prod₂ σ ρ) F) : ∃ f f', Has S σ f ∧ Has S ρ f' ∧ F = f * f' := by sorry

alias «GlobalTheory».«RegType».«series_prod₂» := P2M_GlobalTheory_RegType_series_prod__2e181388e61f

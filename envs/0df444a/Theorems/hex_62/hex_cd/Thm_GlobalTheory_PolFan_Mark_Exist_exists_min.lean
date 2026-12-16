-- Prove2me | Theorems.hex_62.hex_cd.Thm_GlobalTheory_PolFan_Mark_Exist_exists_min
-- name    : GlobalTheory.PolFan.Mark.Exist.exists_min
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:23:43.194171+00:00
-- url     : https://prove2.me/theorems/62cdc367-221c-5ead-97d2-6cac35ceb640
-- title:
--   Exist: exists min
-- statement:
--   The Exist construction uses the exists min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExistsMarkedFormInCell.lean#L132-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolFanExistsMarkedFormInCell.lean#L132-L140

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_c5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimLeOfAddCellGenerators
import Definitions.hex_2b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeCellOfInFaceOfCellFormCMFieldStatement
import Definitions.hex_ad.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellLeastDimVanishesWhereFormVanishesDiagonalStatement
import Definitions.hex_f7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvFunEvalZAddOfLinearOnRealCone
import Definitions.hex_66.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSummandsOfEvalZAdditiveCell
import Definitions.hex_bd.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteBilinFormAbsLe
import Definitions.hex_24.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BilinFormExistsPrimitiveOfNeZero
import Definitions.hex_9f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemClosureSumIndecomposableFaceOfAdditiveStatement
import Definitions.hex_04.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanExistsMarkedFormInCell
import Theorems.hex_87.hex_4a.Thm_GlobalTheory_PolFan_IsFine_exists_min
import Theorems.hex_86.hex_9d.Thm_GlobalTheory_SS_Slope_exists_min
import Theorems.hex_4c.hex_90.Thm_GlobalTheory_SS_WeakNeronEx_exists_min
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_d5.hex_7a.Thm_GlobalTheory_ZH_Weights_exists_min

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.Mark
open GlobalTheory.PolFan.Mark.Exist
variable {O : Type} [CommRing O] {bar : O → O} {q : ℕ} {ψ lab : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X]

theorem GlobalTheory.PolFan.Mark.Exist.exists_min (hl : IsCarrierDim bar q ψ lab) (hX : Module.finrank O X ≤ q) {m : ℕ}
    {γ : Fin m → LinearMap.BilinForm ℤ X} (hγ : IsCell bar ψ γ) {x : LinearMap.BilinForm ℤ X} (hx : InRCone γ x) :
    ∃ (n : ℕ) (τ : Fin n → LinearMap.BilinForm ℤ X), IsCell bar ψ τ ∧ InRCone τ x ∧ (genRank τ : ℝ) = lab.evalZ x := by sorry

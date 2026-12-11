-- Prove2me | Theorems.hex_aa.hex_90.Thm_GlobalTheory_DblRestrictChar_dbl_diag_box
-- name    : GlobalTheory.DblRestrictChar.dbl_diag_box
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:43:15.311047+00:00
-- url     : https://prove2.me/theorems/aa90ecc5-3d23-5f8c-9fdf-6321ca24d5cf
-- title:
--   Dbl Restrict Char: dbl diag box
-- statement:
--   The Dbl Restrict Char construction uses the dbl diag box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilDatumDiagActsOnExternalProduct.lean#L25-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilDatumDiagActsOnExternalProduct.lean#L25-L59

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
import Definitions.hex_23.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawOneSourceOrthogonalSumTargets
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_da.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridHeckeCharactersExist
import Definitions.hex_70.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilDatumDiagActsOnExternalProduct
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DblRestrictChar
open Formalism.IndefR.Datum
set_option maxHeartbeats 1000000

theorem GlobalTheory.DblRestrictChar.dbl_diag_box : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) →
    ∀ (S T : HSp D) (χS χT : (AE D)ˣ →* Circle)
      (ω : GA D S × GA D T →* Module.End ℂ (Formalism.IndefR.Datum.WO S T → ℂ)),
      Formalism.IndefR.Datum.IsWeilDatumO ψ S T χS χT ω →
      ∀ ωd : GA D S × GA D (GlobalTheory.Doubling.dblSp T) →* Module.End ℂ (Formalism.IndefR.Datum.WO S (GlobalTheory.Doubling.dblSp T) → ℂ),
        Formalism.IndefR.Datum.IsWeilDatumO ψ S (GlobalTheory.Doubling.dblSp T) χS 1 ωd →
        (∀ (h : GA D T) (hd : GA D (GlobalTheory.Doubling.dblSp T)),
          Formalism.L2.Theta.mt (GlobalTheory.Doubling.dblSp T) hd =
            Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (Formalism.L2.Theta.mt T h) 0 0 1) →
          ∃ c : ℂ, ∀ f₁ f₂ : Formalism.IndefR.Datum.WO S T → ℂ,
            Formalism.IndefR.Datum.IsThetaFunO ψ S T f₁ → Formalism.IndefR.Datum.IsThetaFunO ψ S T f₂ →
              ωd (1, hd) (fun w : Formalism.IndefR.Datum.WO S (GlobalTheory.Doubling.dblSp T) => f₁ (w.submatrix (finSumFinEquiv ∘ Sum.inl) id) * star (f₂ (w.submatrix (finSumFinEquiv ∘ Sum.inr) id))) = c • (fun w : Formalism.IndefR.Datum.WO S (GlobalTheory.Doubling.dblSp T) => ω (1, h) f₁ (w.submatrix (finSumFinEquiv ∘ Sum.inl) id) * star (f₂ (w.submatrix (finSumFinEquiv ∘ Sum.inr) id)))) →
        ∀ (h : GA D T) (hd : GA D (GlobalTheory.Doubling.dblSp T)),
          Formalism.L2.Theta.mt (GlobalTheory.Doubling.dblSp T) hd =
            Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (Formalism.L2.Theta.mt T h) 0 0 1) →
          ∀ f₁ f₂ : Formalism.IndefR.Datum.WO S T → ℂ,
            Formalism.IndefR.Datum.IsThetaFunO ψ S T f₁ → Formalism.IndefR.Datum.IsThetaFunO ψ S T f₂ →
              ωd (1, hd) (fun w : Formalism.IndefR.Datum.WO S (GlobalTheory.Doubling.dblSp T) => f₁ (w.submatrix (finSumFinEquiv ∘ Sum.inl) id) * star (f₂ (w.submatrix (finSumFinEquiv ∘ Sum.inr) id))) = (fun w : Formalism.IndefR.Datum.WO S (GlobalTheory.Doubling.dblSp T) => ω (1, h) f₁ (w.submatrix (finSumFinEquiv ∘ Sum.inl) id) * star (f₂ (w.submatrix (finSumFinEquiv ∘ Sum.inr) id))) := by sorry

-- Prove2me | Theorems.hex_69.hex_6d.Thm_GlobalTheory_LamInstall_exists_reading
-- name    : GlobalTheory.LamInstall.exists_reading
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:45:50.26218+00:00
-- url     : https://prove2.me/theorems/696d7e5e-db9d-57e1-9a97-7dc740079009
-- title:
--   Lam Install: exists reading
-- statement:
--   The Lam Install construction uses the exists reading property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsToricCharactersInTwistCoefficientRings.lean#L23-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsToricCharactersInTwistCoefficientRings.lean#L23-L56

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_00.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetHypOfIsTripleOfGalHodge
import Definitions.hex_1a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwLFull
import Definitions.hex_b5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTwLFullTeich
import Definitions.hex_d0.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideBKeep
import Definitions.hex_18.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSqNonsplit
import Definitions.hex_f5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistCharacterIsLadicOfFiniteOrderHeckeStatement
import Definitions.hex_c8.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistCharacterEqGaloisOfLadicUnitaryHeckeStatement
import Definitions.hex_ef.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsToricCharactersInTwistCoefficientRings
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_92.Thm_GlobalTheory_EigTie_ResTied_exists_reading
import Theorems.hex_3d.hex_32.Thm_GlobalTheory_LamTie_TrueList_exists_reading

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie NumberField IsDedekindDomain Polynomial
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LamInstall
open ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2.NT Neutral.B1 GlobalTheory.HeckeGal GlobalTheory.GalChar GlobalTheory.LamTie GlobalTheory.LamTie.TrueList
attribute [local instance 10000] GlobalTheory.GalChar.isTorsionFree_field

theorem GlobalTheory.LamInstall.exists_reading {D : D7} {N : NData D.R D.host D.what₂} (T : TwR D.LL0 N) (i : T.Tw) :
    ∃ (κ : FractionRing (T.O0 i) →+* Qbar (T.l i)) (ι : Qbar (T.l i) ≃+* ℂ),
      (∀ z : ℤ_[T.l i], κ (algebraMap (T.O0 i) _ (algebraMap ℤ_[T.l i] (T.O0 i) z)) =
        algebraMap ℚ_[T.l i] (Qbar (T.l i)) (z : ℚ_[T.l i])) ∧
      ∀ x : D.LL0, ι (κ (T.emb0 i x)) = D.what₂.embLL (x : D.what₂.LL) := by sorry

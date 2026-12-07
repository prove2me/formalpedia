-- Prove2me | Theorems.hex_af.hex_07.Thm_GlobalTheory_LatCmpQ_nsmul_mulVec_eq
-- name    : GlobalTheory.LatCmpQ.nsmul_mulVec_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:44:28.857485+00:00
-- url     : https://prove2.me/theorems/af0718f9-043d-580c-b989-57daacede81c
-- title:
--   Lat Cmp Q: nsmul mul Vec eq
-- statement:
--   The Lat Cmp Q construction uses the nsmul mul Vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitPlacesTranslationLatticeBoundedNorm.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SplitPlacesTranslationLatticeBoundedNorm.lean#L16-L28

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_8d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLatAtIffHat
import Definitions.hex_44.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNsmulMemOfSpan
import Definitions.hex_50.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqSmulMulVecMemHat
import Definitions.hex_72.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CongOneOfSuppAt
import Definitions.hex_07.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlacesTranslationLatticeBoundedNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.LatCmpQ

theorem GlobalTheory.LatCmpQ.nsmul_mulVec_eq {R : Type*} [CommRing R] {n : ℕ} (N m : ℕ) (g w : Matrix (Fin n) (Fin n) R)
    (hwe : ∀ i j, (N : R) * (g i j - (1 : Matrix (Fin n) (Fin n) R) i j) = (m : R) * w i j) (y : Fin n → R) :
    N • (g *ᵥ y) = N • y + m • (w *ᵥ y) := by sorry

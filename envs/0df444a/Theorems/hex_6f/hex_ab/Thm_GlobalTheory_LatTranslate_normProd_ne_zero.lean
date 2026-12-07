-- Prove2me | Theorems.hex_6f.hex_ab.Thm_GlobalTheory_LatTranslate_normProd_ne_zero
-- name    : GlobalTheory.LatTranslate.normProd_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:55:08.005423+00:00
-- url     : https://prove2.me/theorems/6fabd792-35eb-5ce0-bfe0-e7b00782e666
-- title:
--   Lat Translate: norm Prod ne zero
-- statement:
--   The Lat Translate construction uses the norm Prod ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoefLatLeTranslateSplitPlacesPrimeToL.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoefLatLeTranslateSplitPlacesPrimeToL.lean#L41-L45

import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlacesTranslationLatticeBoundedNormStatement
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAdelicPointLatticeIsLatticeStatement
import Definitions.hex_1f.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualWeylLatticeExistsNatPowSmulMemStatement
import Definitions.hex_69.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvPlaceNormProductMemCoefficientRingStatement
import Definitions.hex_84.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefLatLeTranslateSplitPlacesPrimeToL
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
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LatTranslate

theorem GlobalTheory.LatTranslate.normProd_ne_zero {D : D7} (Q : Finset (Pl D.host.E)) : normProd Q ≠ 0 := by sorry

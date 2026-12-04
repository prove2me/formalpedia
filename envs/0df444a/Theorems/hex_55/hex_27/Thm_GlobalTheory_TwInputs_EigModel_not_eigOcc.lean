-- Prove2me | Theorems.hex_55.hex_27.Thm_GlobalTheory_TwInputs_EigModel_not_eigOcc
-- name    : GlobalTheory.TwInputs.EigModel.not_eigOcc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:20:44.831596+00:00
-- url     : https://prove2.me/theorems/5527500a-cc42-546a-a4b4-d0d030edd7cc
-- title:
--   Eig Model: not eig Occ
-- statement:
--   The Eig Model construction uses the not eig Occ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MeetsReferenceOfMeetsAll.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MeetsReferenceOfMeetsAll.lean#L86-L89

import Mathlib
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Definitions.hex_f9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTripleForOfOff
import Definitions.hex_49.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MeetsReferenceOfMeetsAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.EigModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory.Triple (heckeVal satake muBase)
variable {D : D7}
variable {cf : CharFrame D} {Rw : RowSide D} {Sb : Finset (PlE D.host)} {eig : ℕ → D.what₂.FT → ℕ → PlE D.host → ↥D.LL0}

theorem GlobalTheory.TwInputs.EigModel.not_eigOcc (S : RatDat D.ntw) (θ) (hL) {j} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) {σ} (ho : D.what₂.isot j σ ≠ ⊥)
    (hg : D.nd.goodRow σ) (hb : goodL D S θ j = ⊥) : ¬ EigOcc D S θ hL Sb eig := by sorry

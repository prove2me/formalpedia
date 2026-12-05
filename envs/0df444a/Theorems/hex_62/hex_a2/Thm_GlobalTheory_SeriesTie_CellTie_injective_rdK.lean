-- Prove2me | Theorems.hex_62.hex_a2.Thm_GlobalTheory_SeriesTie_CellTie_injective_rdK
-- name    : GlobalTheory.SeriesTie.CellTie.injective_rdK
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:16:08.44712+00:00
-- url     : https://prove2.me/theorems/62a2d9a8-7a42-5612-8a47-fd87bfd95467
-- title:
--   Cell Tie: injective rd K
-- statement:
--   The Cell Tie construction uses the injective rd K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/AdmQAdmissibleConjugatePairPlaces.lean#L121-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/AdmQAdmissibleConjugatePairPlaces.lean#L121-L128

import Mathlib
import Definitions.hex_2c.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiniteDimensionalSpan
import Definitions.hex_c1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnivCharWithUnivChar
import Definitions.hex_cc.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmQAdmissibleConjugatePairPlaces
import Theorems.hex_9a.hex_39.Thm_GlobalTheory_SeriesTie_Faithful_injective_rdK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF Vc Wc)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
open Formalism.MainNotions.NAdm (TWSet AdmQ)
open GlobalTheory.UnivChar (IsUnivChar withUnivChar)
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable {ρ : Setup X} {Y : NExp D.R D.host D.what₂ D.LL0 N X} {i : X.Tw} {j : Fin D.R.m} {b : Bool} (rd : Rd ρ Y i j b)
variable {rd}

theorem GlobalTheory.SeriesTie.CellTie.injective_rdK {hρ : ρ.Good} (T : CellTie hρ Y rd) (k : ℕ) : Function.Injective (rdK rd hρ k) := by sorry

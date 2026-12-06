-- Prove2me | Theorems.hex_be.hex_57.Thm_GlobalTheory_SeriesTie_mtLat_fg_of_reps
-- name    : GlobalTheory.SeriesTie.mtLat_fg_of_reps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:14:53.676495+00:00
-- url     : https://prove2.me/theorems/be57c930-67ab-57e6-82ee-37ddaa60a681
-- title:
--   Series Tie: mt Lat fg of reps
-- statement:
--   The Series Tie construction uses the mt Lat fg of reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MtLatFgOfReps.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MtLatFgOfReps.lean#L50-L54

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockHarmonicLatticeFgAndSpansValueSpaceStatement
import Definitions.hex_4f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistingCharacterAdmissibleGaloisTwistGoodStatement
import Definitions.hex_6a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MtLatFgOfReps
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeriesTie
variable {D : D7} {S T : HSp D} {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ}
  {emb : D.what₂.Tau → (D.host.E →+* K)} {O : Subring ℂ}

theorem GlobalTheory.SeriesTie.mtLat_fg_of_reps [IsNoetherianRing O] (B : Base S T) (t : Twist D Circle) {I : Type} [Finite I] {y : I → Bridge.Gf S}
    (hy : Bridge.IsReps (Bridge.ratF S) (B.levJ t) y) (hfg : ∀ c, (B.coefLat σ emb O (y c)).FG) :
    (B.mtLat σ emb O t).FG := by sorry

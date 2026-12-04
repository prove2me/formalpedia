-- Prove2me | Theorems.hex_da.hex_a6.Thm_GlobalTheory_FunObj_Normal_jetTab_vacuum
-- name    : GlobalTheory.FunObj.Normal.jetTab_vacuum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:03:56.656204+00:00
-- url     : https://prove2.me/theorems/daa6eadc-4991-5428-ab0e-4f1356f837cc
-- title:
--   Normal: jet Tab vacuum
-- statement:
--   The Normal construction uses the jet Tab vacuum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KernelNormConstantSpec.lean#L345-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/KernelNormConstantSpec.lean#L345-L352

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type}
variable {L : LevCh D T} {sc : Consts} (G : ChiGrid.GridData L sc)
variable {G} (W : G.Weil)
open GlobalTheory.FunObj.Normal
variable {W} {U : Set T} {N : Std G U} (Z : Normal W N) {t : T} {p : Pair T}

theorem GlobalTheory.FunObj.Normal.jetTab_vacuum (t : T) (hp : DefPair D.R.m p) (k : DVar D.what₂.Tau (G.V p.small).rank (G.V p.big).rank →₀ ℕ) :
    jetTab W N.frC p (Z.vec (FinDatum.vacuum G t p)) ((N.u _)⁻¹ * N.u _) ((N.u _)⁻¹ * N.u _) k =
      Z.c0 p * opp p (((k.mapDomain (fvar G p)).prod fun v n => period Z.δ v.1 ^ n) *
        Formalism.MainNotions.GL3Theta.applyAt0 D (monomial (k.mapDomain (fvar G p)) 1) (Z.e0 p)) := by sorry

-- Prove2me | Theorems.hex_96.hex_88.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaPrimeMultiplicity_IsThetaPrimeMult_integral
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ThetaPrimeMultiplicity.IsThetaPrimeMult.integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:49.934192+00:00
-- url     : https://prove2.me/theorems/9688e894-9c9f-5f3e-97eb-772f8f47b89f
-- title:
--   Is Theta Prime Mult: integral
-- statement:
--   The Is Theta Prime Mult construction uses the integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ThetaPrimeMultiplicity.lean#L37-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ThetaPrimeMultiplicity.lean#L37-L49

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_42.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaPrimeMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ThetaPrimeMultiplicity
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 1000000

theorem GlobalTheory.IndefiniteRowSideFullHecke.ThetaPrimeMultiplicity.IsThetaPrimeMult.integral {R : RealDat D A Ks} {i : Fin D.R.m} {t : T}
    {y : (R.HV i t).H →ₗ[ℂ] MMap (R.MW i (sg0 D A))} (h : IsThetaPrimeMult R i t y)
    (x : (R.HV i t).H) (v : ∀ ρ, lowT (R.MW i (sg0 D A)) ρ) (g : GA D (Wc D i)) :
    IntegrableOn (fun u : GA D (Vc D i) =>
        R.ωP i t (u, g) (R.ptP i t (R.ioP i (PiTensorProduct.tprod ℂ v) (R.extV i t x u))) 0) (R.fdV i t) (R.νV i t) ∧
      y x (fun ρ => (v ρ : (R.MW i (sg0 D A)).sm ρ)) g =
        ∫ u in R.fdV i t, R.ωP i t (u, g) (R.ptP i t (R.ioP i (PiTensorProduct.tprod ℂ v) (R.extV i t x u))) 0 ∂(R.νV i t) := by sorry

-- Prove2me | Theorems.hex_53.hex_b2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LatticePartsOverBalls_ReadPinned_eval
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LatticePartsOverBalls.ReadPinned.eval
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:14:43.081328+00:00
-- url     : https://prove2.me/theorems/53b24092-6c94-5838-9739-59d343d09dde
-- title:
--   Read Pinned: eval
-- statement:
--   The Read Pinned construction uses the eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SupremumKeepingLattice.lean#L175-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/SupremumKeepingLattice.lean#L175-L180

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_8d.hex_00.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeckeJ
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_88.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumKeepingLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LatticePartsOverBalls
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalLatticeThetaValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (i : Fin D.R.m)
variable {T R κ v₀ i}

theorem GlobalTheory.IndefiniteRowSideFullHecke.LatticePartsOverBalls.ReadPinned.eval (fw : FWTie T R κ v₀) (H : ReadPinned T R κ v₀ i)
    (hV : T.V ((i : ℕ) + 1) (res T (sg0 D A)) = Wc D i) (f : Cu T κ i) :
    evAt R i (sg0 D A) (v₀ i (sg0 D A)) (fw.jK i (sg0 D A) f) = phiC T hV (wtA (κ i)) (f : T.R ((i : ℕ) + 1)) := by sorry

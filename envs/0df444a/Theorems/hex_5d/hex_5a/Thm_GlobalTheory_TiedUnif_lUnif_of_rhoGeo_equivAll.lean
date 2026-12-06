-- Prove2me | Theorems.hex_5d.hex_5a.Thm_GlobalTheory_TiedUnif_lUnif_of_rhoGeo_equivAll
-- name    : GlobalTheory.TiedUnif.lUnif_of_rhoGeo_equivAll
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:42:18.063414+00:00
-- url     : https://prove2.me/theorems/5d5a4ffd-4e23-5461-9a8a-65cbc770911b
-- title:
--   Tied Unif: l Unif of rho Geo equiv All
-- statement:
--   The Tied Unif construction uses the l Unif of rho Geo equiv All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LUnifOfRhoGeoEquivAll.lean#L407-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LUnifOfRhoGeoEquivAll.lean#L407-L411

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
variable {O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)}
variable {F : Face D A}

theorem GlobalTheory.TiedUnif.lUnif_of_rhoGeo_equivAll (t : FWTie T R κ v₀) (hM : R.IsModels) (hG : R.IsGrp F) (hb : BarTie t) (hr : RhoGeo t O)
    (ha : EquivAll T R κ O) (hx : EquivConstExist T R κ O) (hu : JUnif T R κ v₀) : R.LUnif := by sorry

-- Prove2me | Theorems.hex_8b.hex_4b.Thm_UpperTheory_Mem_GeoExt_center_map
-- name    : UpperTheory.Mem.GeoExt.center_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:01:18.786879+00:00
-- url     : https://prove2.me/theorems/8b4bfe41-ac8f-5dfd-bc66-f406600512aa
-- title:
--   Geo Ext: center map
-- statement:
--   The Geo Ext construction uses the center map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/SemilinearForms/GeoExtTies.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/SemilinearForms/GeoExtTies.lean#L31-L36

import Mathlib
import Definitions.hex_44.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivLift
import Definitions.hex_31.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadingEqZero
import Definitions.hex_64.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivAllEnl
import Definitions.hex_fe.hex_e5.Def_Development_AutomorphicArithmetic_UnitTensorPairings_GeometricActionOverCoefficientExtension
import Definitions.hex_7c.hex_6f.Def_Development_AutomorphicArithmetic_UnitTensorPairings_ThetaLiftDataOverCoefficientExtension
import Definitions.hex_5f.hex_4f.Def_Development_AutomorphicArithmetic_UnitTensorPairings_CuspSectionsOverCoefficientExtension
import Definitions.hex_ab.hex_2e.Def_Development_AutomorphicArithmetic_SemilinearForms_GeoExtTies
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Mult GlobalTheory.RealGeo
set_option maxHeartbeats 4000000
open GlobalTheory.OneMapAll GlobalTheory.AdTh GlobalTheory.Mem.R3.Rw.GeoTies
open UpperTheory UpperTheory.Mem UpperTheory.Mem.GeoExt
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {i : Fin D.R.m}
variable {D' : D7} {G' : Type} [Group G'] [Fintype G'] {Pl0' T0' : Type} {A' : FamIn D'.what₂.LL G' Pl0' T0' D'.R.m}
  {T' : CoreJ D'} [Algebra T'.Q.c.F D'.what₂.LL] {R' : RealDat D' A' T'.Q.c.F} {κ' : ∀ i : Fin D'.R.m, WeightFamilies.Wt D' ((i : ℕ) + 1)}
  {v₀' : ∀ (i : Fin D'.R.m) (σ : D'.what₂.LL →+* ℂ), (R'.MW i σ).Vec} {i' : Fin D'.R.m}

theorem UpperTheory.Mem.GeoExt.center_map {G G' : Type} [Group G] [Group G'] (φ : G ≃* G') {z : G} (hz : z ∈ Subgroup.center G) :
    φ z ∈ Subgroup.center G' := by sorry

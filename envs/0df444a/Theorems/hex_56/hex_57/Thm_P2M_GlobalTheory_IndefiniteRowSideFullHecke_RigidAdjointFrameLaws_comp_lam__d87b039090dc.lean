-- Prove2me | Theorems.hex_56.hex_57.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_RigidAdjointFrameLaws_comp_lam__d87b039090dc
-- name    : P2M_GlobalTheory_IndefiniteRowSideFullHecke_RigidAdjointFrameLaws_comp_lam__d87b039090dc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:29:13.377193+00:00
-- url     : https://prove2.me/theorems/5657fe70-af9f-4a14-bd79-aed5d38b7922
-- title:
--   P2 M Global Theory Indefinite Row Side Full Hecke Rigid Adjoint Frame Laws comp lam  d87b039090dc: P2 M Global Theory Indefinite Row Side Full Hecke Rigid Adjoint Frame Laws comp lam  d87b039090dc
-- statement:
--   The P2 M Global Theory Indefinite Row Side Full Hecke Rigid Adjoint Frame Laws comp lam  d87b039090dc construction uses the P2 M Global Theory Indefinite Row Side Full Hecke Rigid Adjoint Frame Laws comp lam  d87b039090dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/SymmetricAdjointUnits.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/SymmetricAdjointUnits.lean#L135-L138

import Mathlib
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_JetChartLaws
import Definitions.hex_dc.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubicalPullBaseChangeSt
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws
variable {X₀ : Scheme.{0}} {S : Type} [CommRing S]
variable (G : Over X₀) [GrpObj G] [IsCommMonObj G]
variable (x : Sp S ⟶ X₀) {d : ℕ}
variable {G x}

theorem P2M_GlobalTheory_IndefiniteRowSideFullHecke_RigidAdjointFrameLaws_comp_lam__d87b039090dc {T T' : Over X₀} (h : T' ⟶ T) (p : Fin 2 → (T ⟶ G)) (I : ULift.{0} (Finset (Fin 2))) :
    h.left ≫ lamφ G p I = lamφ G (fun k => h ≫ p k) I := by sorry

alias «GlobalTheory».«IndefiniteRowSideFullHecke».«RigidAdjointFrameLaws».«comp_lamφ» := P2M_GlobalTheory_IndefiniteRowSideFullHecke_RigidAdjointFrameLaws_comp_lam__d87b039090dc

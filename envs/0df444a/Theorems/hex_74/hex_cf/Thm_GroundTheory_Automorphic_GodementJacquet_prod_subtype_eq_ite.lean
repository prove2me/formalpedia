-- Prove2me | Theorems.hex_74.hex_cf.Thm_GroundTheory_Automorphic_GodementJacquet_prod_subtype_eq_ite
-- name    : GroundTheory.Automorphic.GodementJacquet.prod_subtype_eq_ite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:17:08.683439+00:00
-- url     : https://prove2.me/theorems/74cfff8a-c29a-5198-9b2d-73ae4734249a
-- title:
--   Godement Jacquet: prod subtype eq ite
-- statement:
--   The Godement Jacquet construction uses the prod subtype eq ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L134-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L134-L138

import Mathlib
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
import Definitions.hex_a7.hex_4a.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Measures MeasureTheory
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
omit [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.prod_subtype_eq_ite {M : Type*} [CommMonoid M] (P : Fin n × Fin n → Prop) [DecidablePred P]
    (g : Fin n × Fin n → M) :
    ∏ s : {ij : Fin n × Fin n // P ij}, g s.1 = ∏ ij, if P ij then g ij else 1 := by sorry

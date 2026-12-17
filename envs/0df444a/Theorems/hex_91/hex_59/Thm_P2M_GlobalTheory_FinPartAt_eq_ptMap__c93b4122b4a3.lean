-- Prove2me | Theorems.hex_91.hex_59.Thm_P2M_GlobalTheory_FinPartAt_eq_ptMap__c93b4122b4a3
-- name    : P2M_GlobalTheory_FinPartAt_eq_ptMap__c93b4122b4a3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:22:55.051519+00:00
-- url     : https://prove2.me/theorems/91592237-6985-5668-89b8-460fb4c999c0
-- title:
--   P2 M Global Theory Fin Part At eq pt Map  c93b4122b4a3: P2 M Global Theory Fin Part At eq pt Map  c93b4122b4a3
-- statement:
--   The P2 M Global Theory Fin Part At eq pt Map  c93b4122b4a3 construction uses the P2 M Global Theory Fin Part At eq pt Map  c93b4122b4a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateGluedSection.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateGluedSection.lean#L19-L30

import Mathlib
import Definitions.hex_fe.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PtMapDualBCLeft
import Definitions.hex_b8.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateGluedSection
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
open GlobalTheory.FlatModel GlobalTheory.FinPartAt
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.FinPartAt

theorem P2M_GlobalTheory_FinPartAt_eq_ptMap__c93b4122b4a3 {O : Type} [CommRing O] {D B : Type} [CommRing D] [Algebra O D] [CommRing B] [Algebra O B]
    (x : specO O D ⟶ specO O B) : ∃ α : B →ₐ[O] D, x = ptMap α := by sorry

alias «GlobalTheory».«FinPartAt».«eq_ptMap'» := P2M_GlobalTheory_FinPartAt_eq_ptMap__c93b4122b4a3

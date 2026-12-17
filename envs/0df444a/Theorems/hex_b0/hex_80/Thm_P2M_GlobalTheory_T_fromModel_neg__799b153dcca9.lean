-- Prove2me | Theorems.hex_b0.hex_80.Thm_P2M_GlobalTheory_T_fromModel_neg__799b153dcca9
-- name    : P2M_GlobalTheory_T_fromModel_neg__799b153dcca9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:44:04.70805+00:00
-- url     : https://prove2.me/theorems/b080cead-83b0-5d3c-80e4-cb6afeb3966c
-- title:
--   P2 M Global Theory T from Model neg  799b153dcca9: P2 M Global Theory T from Model neg  799b153dcca9
-- statement:
--   The P2 M Global Theory T from Model neg  799b153dcca9 construction uses the P2 M Global Theory T from Model neg  799b153dcca9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FromModelNegStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FromModelNegStatement.lean#L10-L11

import Mathlib
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_a7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNegStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LineNorm MonObj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_fromModel_neg__799b153dcca9 : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (Δ : Y.Dv) (t : Y.X → Y.Fnˣ) (φ : PtFn Y), (∀ y, Δ.IsEqn y (t y)) → FromModel Y Δ t φ → FromModel Y (-Δ) (fun y => (t y)⁻¹) (fun v e y => -φ v e y) := by sorry

alias «GlobalTheory».«T».«fromModel_neg'» := P2M_GlobalTheory_T_fromModel_neg__799b153dcca9

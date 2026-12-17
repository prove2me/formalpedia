-- Prove2me | Theorems.hex_ad.hex_7b.Thm_P2M_GlobalTheory_T_fromModel_of_locMax__66a44336e96f
-- name    : P2M_GlobalTheory_T_fromModel_of_locMax__66a44336e96f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:32:50.39646+00:00
-- url     : https://prove2.me/theorems/ad7b3891-b8e8-52e4-9c01-08ea95054676
-- title:
--   P2 M Global Theory T from Model of loc Max  66a44336e96f: P2 M Global Theory T from Model of loc Max  66a44336e96f
-- statement:
--   The P2 M Global Theory T from Model of loc Max  66a44336e96f construction uses the P2 M Global Theory T from Model of loc Max  66a44336e96f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FromModelOfLocMaxStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FromModelOfLocMaxStatement.lean#L10-L11

import Mathlib
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMax
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_e9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMaxStatement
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

theorem P2M_GlobalTheory_T_fromModel_of_locMax__66a44336e96f : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (M : GlobalTheory.TrueGeo.Model Y) (Δ : Y.Dv) (t : Y.X → Y.Fnˣ) (φ : PtFn Y), (∀ y, Δ.IsEqn y (t y)) → (∀ z, LocMax M t φ z) → FromModel Y Δ t φ := by sorry

alias «GlobalTheory».«T».«fromModel_of_locMax'» := P2M_GlobalTheory_T_fromModel_of_locMax__66a44336e96f

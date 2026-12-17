-- Prove2me | Theorems.hex_ad.hex_b1.Thm_GlobalTheory_ConstLat_CramerFrame_fnEquiv_transport
-- name    : GlobalTheory.ConstLat.CramerFrame.fnEquiv_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:58:40.130405+00:00
-- url     : https://prove2.me/theorems/adb1b2ef-012e-5f69-8210-351760eb122c
-- title:
--   Cramer Frame: fn Equiv transport
-- statement:
--   The Cramer Frame construction uses the fn Equiv transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FunctionEquivRegularUnitValue.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FunctionEquivRegularUnitValue.lean#L13-L29

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_53.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionEquivRegularUnitValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.CramerFrame

theorem GlobalTheory.ConstLat.CramerFrame.fnEquiv_transport : ∀ {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y), (∀ (z : V.G) (f : V.X.functionField), (RegAt z (fnEquiv V f) ↔ RegAt (V.j z) f) ∧ (UnitAt z (fnEquiv V f) ↔ UnitAt (V.j z) f)) ∧ ∀ {K : Type} [Field K] (z : Sp K ⟶ V.G) (f : V.X.functionField), RegAt (V.j (below z)) f → valAt z (fnEquiv V f) = valAt (z ≫ V.j) f := by sorry

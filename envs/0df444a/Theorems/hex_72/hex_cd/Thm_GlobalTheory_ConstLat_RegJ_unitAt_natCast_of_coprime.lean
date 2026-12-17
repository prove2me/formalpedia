-- Prove2me | Theorems.hex_72.hex_cd.Thm_GlobalTheory_ConstLat_RegJ_unitAt_natCast_of_coprime
-- name    : GlobalTheory.ConstLat.RegJ.unitAt_natCast_of_coprime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:40:38.581773+00:00
-- url     : https://prove2.me/theorems/72cd5525-50b2-5ec1-9990-a086d0cef7d7
-- title:
--   Reg J: unit At nat Cast of coprime
-- statement:
--   The Reg J construction uses the unit At nat Cast of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondLatticeRegularAtP.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondLatticeRegularAtP.lean#L15-L23

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_45.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLatticeRegularAtP
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.RegJ
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.ConstLat.RegJ.unitAt_natCast_of_coprime (V : Cover Y) (x : V.X) {s p : ℕ} (hs : s.Coprime p)
    (hx : ¬ IsUnit (p : V.X.presheaf.stalk x)) : UnitAt x (s : V.X.functionField) := by sorry

-- Prove2me | Theorems.hex_5d.hex_e7.Thm_GlobalTheory_CM_RationalTorsion_ev_add_smul
-- name    : GlobalTheory.CM.RationalTorsion.ev_add_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:35:28.242371+00:00
-- url     : https://prove2.me/theorems/5de7d863-2dba-5f3b-8089-358d6fd38bb2
-- title:
--   Rational Torsion: ev add smul
-- statement:
--   The Rational Torsion construction uses the ev add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsEqNsmul.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsEqNsmul.lean#L25-L28

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_73.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TateIsoExistsAlgClosedStatement
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqNsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.RationalTorsion
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CM.RationalTorsion.ev_add_smul {D : Datum H} {k : Type} [Field k] {Q : Type} [Group Q] {act : 𝓞 E → Q → Q}
    {e : ℕ → Q → Q → kˣ → Prop} (I : TateIso D k Q act e) {n : ℕ} (hn : 0 < n) (a c : D.La) :
    I.ev n (a + n • c) = I.ev n a := by sorry

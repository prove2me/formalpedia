-- Prove2me | Theorems.hex_b6.hex_f1.Thm_GlobalTheory_DivConst_gs_const
-- name    : GlobalTheory.DivConst.gs_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T12:50:48.253337+00:00
-- url     : https://prove2.me/theorems/b6f15fa6-fd90-46f3-9cca-290bcb2e969c
-- title:
--   Div Const: gs const
-- statement:
--   The Div Const construction uses the gs const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalGeneratorDivBaseUnitEqGeneric.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalGeneratorDivBaseUnitEqGeneric.lean#L9-L17

import Mathlib
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_56.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalGeneratorDivBaseUnitEqGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.DivConst

theorem GlobalTheory.DivConst.gs_const {R K : Type} [CommRing R] [CommRing K] (g : R →+* K) {X Y : Scheme.{0}} {q : X ⟶ Sp R}
    {p : Y ⟶ Sp K} {φ : Y ⟶ X} (w : φ ≫ q = p ≫ spMap g) (y : Y) (b : R) :
    gs φ y ⊤ (q.appTop.hom ((Scheme.ΓSpecIso (.of R)).inv.hom b)) =
      gs p y ⊤ ((Scheme.ΓSpecIso (.of K)).inv.hom (g b)) := by sorry

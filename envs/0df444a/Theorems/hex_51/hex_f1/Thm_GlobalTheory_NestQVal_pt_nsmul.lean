-- Prove2me | Theorems.hex_51.hex_f1.Thm_GlobalTheory_NestQVal_pt_nsmul
-- name    : GlobalTheory.NestQVal.pt_nsmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:54:53.273129+00:00
-- url     : https://prove2.me/theorems/51f19df5-70dd-5be6-8c7e-e449047dfbff
-- title:
--   Nest QVal: pt nsmul
-- statement:
--   The Nest QVal construction uses the pt nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/QvalAddTower.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/QvalAddTower.lean#L15-L31

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_QvalAddTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.NestQVal
attribute [local instance] GlobalTheory.TorusExt.gtGroup

theorem GlobalTheory.NestQVal.pt_nsmul {R : Type} [CommRing R] [IsDomain R] {D₀ : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
    {N : NumD F} (ν : NumOf D₀ F N) (h1 : ∀ g, ∃! c, ν.Pt g c)
    (h2 : ∀ g g' g'' c c' c'', ν.Pt g c → ν.Pt g' c' → ν.Pt g'' c'' → (GtPtF.IsAdd g g' g'' ↔ c'' = c * c'))
    {g : GtPtF D₀ F} {c : N.Gt} (hc : ν.Pt g c) (m : ℕ) : ν.Pt (m • g) (c ^ m) := by sorry

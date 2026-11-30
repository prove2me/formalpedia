-- Prove2me | Theorems.hex_98.hex_34.Thm_P2M_PositivityTheory_Xgf_OntoKer___left_8114c0f1c6d0
-- name    : P2M_PositivityTheory_Xgf_OntoKer___left_8114c0f1c6d0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:36:36.450496+00:00
-- url     : https://prove2.me/theorems/9834ee96-52aa-555d-ab7b-7831e76dc5d3
-- title:
--   P2 M Positivity Theory Xgf Onto Ker   left 8114c0f1c6d0: P2 M Positivity Theory Xgf Onto Ker   left 8114c0f1c6d0
-- statement:
--   The P2 M Positivity Theory Xgf Onto Ker   left 8114c0f1c6d0 construction uses the P2 M Positivity Theory Xgf Onto Ker   left 8114c0f1c6d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GOntoKer.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GOntoKer.lean#L58-L59

import Definitions.hex_a1.hex_1e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoA
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_bb.hex_21.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 100000
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.OntoKer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty} {i : Fin FU.n}
  {Z : ∀ b : Bool, Curve0 H (sgnRt H b)} {P : (FU.Di i).La →+ (Fin g → ℂ)} {hP : IsPeriod (FU.Di i) ty P}
  (X : CMPack Z c FU i hP)

theorem P2M_PositivityTheory_Xgf_OntoKer___left_8114c0f1c6d0 (x : TK X ⟶ X.t.G) : (Φ X x).left = x.left ≫ X.m'.φ := by sorry

alias «PositivityTheory».«Xgf».«OntoKer».«Φ_left» := P2M_PositivityTheory_Xgf_OntoKer___left_8114c0f1c6d0

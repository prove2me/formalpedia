-- Prove2me | Theorems.hex_81.hex_12.Thm_GlobalTheory_T_relAmple_lineBundle_of_positive_hermitian_cm_form
-- name    : GlobalTheory.T.relAmple_lineBundle_of_positive_hermitian_cm_form
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:14:10.925113+00:00
-- url     : https://prove2.me/theorems/8112a035-4192-582f-bca3-510130cbce0a
-- title:
--   T: rel Ample line Bundle of positive hermitian cm form
-- statement:
--   The T construction uses the rel Ample line Bundle of positive hermitian cm form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/RelAmpleLineBundleOfPositiveHermitianCmFormStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/RelAmpleLineBundleOfPositiveHermitianCmFormStatement.lean#L10-L11

import Mathlib
import Definitions.hex_37.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RelAmpleLineBundleOfPositiveHermitianCmForm
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_0a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RelAmpleLineBundleOfPositiveHermitianCmFormStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.relAmple_lineBundle_of_positive_hermitian_cm_form : Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsNoetherianRing R] (ω : R) (C : Ell H R ω) (D : Datum H) (ε : ℤˣ) (h : D.La → D.La → OK H) (A : Over (Sp R)) [GrpObj A] [IsCommMonObj A] (b : OAct (OK H) A) (t : Serre.IsTensor A b C.P.A C.act D.La) (N : LB A.left), IsKForm D ε h → (∀ x : D.La, x ≠ 0 → 0 < (ε : ℤ) * D.EF (H.w0 • x) x) → N.IsLB → (∃ t : LB.Gen (Theta A N), t.IsGen) → LBIso N (cubeLB A ![𝟙 A, b.act (wK H)] N) → (∀ m m', LamEq N (t.tmul m) (t.tmul m') C.P.L (C.act.act (h m m')) (𝟙 C.P.A)) → Out.RelAmple A N := by sorry

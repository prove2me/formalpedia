-- Prove2me | Theorems.hex_d5.hex_51.Thm_GlobalTheory_CM_ExSt_hypotheses_inhabited
-- name    : GlobalTheory.CM.ExSt.hypotheses_inhabited
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:20:50.81141+00:00
-- url     : https://prove2.me/theorems/d5519c28-fb8f-5a75-9562-b724c2f03565
-- title:
--   Ex St: hypotheses inhabited
-- statement:
--   The Ex St construction uses the hypotheses inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/ExistsPrincipalLattice.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/ExistsPrincipalLattice.lean#L67-L75

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_60.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Theorems.hex_40.hex_38.Thm_GlobalTheory_PureType_hypotheses_inhabited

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
noncomputable section
open GlobalTheory GlobalTheory.CM
open GlobalTheory.CM.ExSt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CM.ExSt.hypotheses_inhabited :
    (∃ (D : Datum LatModel.host) (_ : Level LatModel.host), D.p = 0 ∧ D.q = 1) ∧
    ∃ (D : Datum LatModel.host) (l : Level LatModel.host), D.p = 1 ∧ D.q = 0 ∧ (N1ab → N1c →
      ∃ (Xo : Moduli D l) (g : ℕ) (ty : Fin g → (LatModel.CyclotomicFieldTwentyEight →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty)
        (i : Fin FU.n) (Pe : (FU.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (FU.Di i) ty Pe) (Z : CMLat hP D.p D.q),
        Nontrivial (FU.Di i).La ∧ ∀ j, Function.Injective (Z.f j) ∧ Z.hh j = 1) := by sorry

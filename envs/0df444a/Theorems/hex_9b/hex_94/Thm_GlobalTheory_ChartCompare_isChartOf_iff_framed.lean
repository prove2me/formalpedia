-- Prove2me | Theorems.hex_9b.hex_94.Thm_GlobalTheory_ChartCompare_isChartOf_iff_framed
-- name    : GlobalTheory.ChartCompare.isChartOf_iff_framed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:07:53.646799+00:00
-- url     : https://prove2.me/theorems/9b9461c6-4d26-5340-8d4d-ded9b379ceb0
-- title:
--   Chart Compare: is Chart Of iff framed
-- statement:
--   The Chart Compare construction uses the is Chart Of iff framed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/DifBijectiveOfParam.lean#L471-L476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/DifBijectiveOfParam.lean#L471-L476

import Mathlib
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_JetChartLaws
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_c8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueCoord
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChartCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.FrameTangent
open MvPolynomial (X C)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) {d : ℕ}

theorem GlobalTheory.ChartCompare.isChartOf_iff_framed (j : JetPts Xo.univ.t.G y.x d) (GG : Germ.FGLaw S d) (A : Germ.OAct (𝓞 E) GG)
    (uvec : Lt1 Dw → Fin d → S) :
    IsChartOf Xo.univ.t y.x j GG A (fun ℓ : Lt1 Dw => y.u ℓ.1 ℓ.2) uvec ↔
      IsChartG Xo.univ.t y.x d GG.F A.act (fun ℓ => y.u ℓ.1 ℓ.2) uvec (famEquiv y.x _ d j) := by sorry

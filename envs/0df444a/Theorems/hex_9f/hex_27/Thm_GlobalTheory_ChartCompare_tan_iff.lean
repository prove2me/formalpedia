-- Prove2me | Theorems.hex_9f.hex_27.Thm_GlobalTheory_ChartCompare_tan_iff
-- name    : GlobalTheory.ChartCompare.tan_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:52:12.651743+00:00
-- url     : https://prove2.me/theorems/9f27c38f-2f84-4e35-9b49-dfcf12e77d2c
-- title:
--   Chart Compare: tan iff
-- statement:
--   The Chart Compare construction uses the tan iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/DifBijectiveOfParam.lean#L388-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/DifBijectiveOfParam.lean#L388-L403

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {d : ℕ} {κ : Type} [Fintype κ]
variable (j : JetPts t.G x0 d)

theorem GlobalTheory.ChartCompare.tan_iff (h0 : algMap x0 (jetAug : Jet S (Fin d) 1 →ₐ[S] S) ≫ j 1 = 1)
    (v : Sp (DualNumber S) ⟶ t.G.left) (c : Fin d → S) :
    TanIs t.G x0 j v c ↔ IsCombAtG t x0 (fun i : Fin d => (homAt x0
      (jetTan ((0 : Fin 1), i) : Jet S (Fin 1 × Fin d) (0 + 1) →ₐ[S] DualNumber S) ≫ famEquiv x0 t.G d j 1).left) c v := by sorry

-- Prove2me | Theorems.hex_50.hex_04.Thm_P2M_GlobalTheory_ChartCompare_basis_iff__63efddd5cf09
-- name    : P2M_GlobalTheory_ChartCompare_basis_iff__63efddd5cf09
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:28:24.320309+00:00
-- url     : https://prove2.me/theorems/5004354b-45b2-54c3-9bdd-53b31175d66f
-- title:
--   P2 M Global Theory Chart Compare basis iff  63efddd5cf09: P2 M Global Theory Chart Compare basis iff  63efddd5cf09
-- statement:
--   The P2 M Global Theory Chart Compare basis iff  63efddd5cf09 construction uses the P2 M Global Theory Chart Compare basis iff  63efddd5cf09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/DifBijectiveOfParam.lean#L412-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/DifBijectiveOfParam.lean#L412-L416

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

theorem P2M_GlobalTheory_ChartCompare_basis_iff__63efddd5cf09 (c : κ → Fin d → S) :
    (∀ v : Fin d → S, ∃! a : κ → S, ∀ i, ∑ ℓ, a ℓ * c ℓ i = v i) ↔ Function.Bijective (Fintype.linearCombination S c) := by sorry

alias «GlobalTheory».«ChartCompare».«basis_iff'» := P2M_GlobalTheory_ChartCompare_basis_iff__63efddd5cf09

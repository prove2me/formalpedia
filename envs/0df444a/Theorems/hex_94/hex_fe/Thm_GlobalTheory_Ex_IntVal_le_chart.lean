-- Prove2me | Theorems.hex_94.hex_fe.Thm_GlobalTheory_Ex_IntVal_le_chart
-- name    : GlobalTheory.Ex.IntVal.le_chart
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:35:41.307063+00:00
-- url     : https://prove2.me/theorems/94feab06-f3af-57dd-af13-2e524940736f
-- title:
--   Int Val: le chart
-- statement:
--   The Int Val construction uses the le chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationValuesIntOfAdmissibleBase.lean#L122-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationValuesIntOfAdmissibleBase.lean#L122-L128

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBimultiplicativeOfSecondQuotConst
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBase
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
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.IntVal
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} {ν : NumOf D F N} {S : ValuationSubring F}

theorem GlobalTheory.Ex.IntVal.le_chart (hI : ν.Integral S) (x₀ : Sp S ⟶ D.P.A.left)
    (h : (spMap S.subtype ≫ x₀) ≫ D.P.A.hom = (TF (R := R) F).hom) :
    ⊤ ≤ x₀ ⁻¹ᵁ D.P.L.U (ν.J (spMap S.subtype ≫ x₀)) := by sorry

-- Prove2me | Theorems.hex_d2.hex_4a.Thm_GlobalTheory_Ex_IntVal_exists_ext
-- name    : GlobalTheory.Ex.IntVal.exists_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:05:39.22771+00:00
-- url     : https://prove2.me/theorems/d24a96ef-1873-5d9d-abde-0be280bc4f0f
-- title:
--   Int Val: exists ext
-- statement:
--   The Int Val construction uses the exists ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationValuesIntOfAdmissibleBase.lean#L138-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/DegenerationValuesIntOfAdmissibleBase.lean#L138-L143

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

theorem GlobalTheory.Ex.IntVal.exists_ext (hI : ν.Integral S) (g : R →+* S) (hg : spMap S.subtype ≫ spMap g = (TF (R := R) F).hom)
    (x : TF (R := R) F ⟶ D.P.A) :
    ∃ x₀ : Over.mk (spMap g) ⟶ D.P.A, (Over.homMk (spMap S.subtype) hg : TF (R := R) F ⟶ Over.mk (spMap g)) ≫ x₀ = x := by sorry

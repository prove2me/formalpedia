-- Prove2me | Theorems.hex_ad.hex_d8.Thm_GlobalTheory_DivPtsUnram_exists_unram
-- name    : GlobalTheory.DivPtsUnram.exists_unram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:15:42.080886+00:00
-- url     : https://prove2.me/theorems/add8370f-59a5-5c9c-b412-8a404c668356
-- title:
--   Div Pts Unram: exists unram
-- statement:
--   The Div Pts Unram construction uses the exists unram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientPointsFirstCoordinateUnramifiedSubring.lean#L71-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientPointsFirstCoordinateUnramifiedSubring.lean#L71-L141

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramSub
import Definitions.hex_9b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnramifiedExtTorsionPointsGoodReduction
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_d4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientPointsFirstCoordinateUnramifiedSubring
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.DivPtsUnram

theorem GlobalTheory.DivPtsUnram.exists_unram (hL : MulNSt) {V F : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field F]
    [IsAlgClosed F] (iV : V →+* F) (hiV : Function.Injective iV) (P : PolAV (Sp V)) (k : ℕ) (hk : IsUnit (k : V))
    {I : Type} [Finite I] (s : I → (Sp V ⟶ P.A.left)) (hs : ∀ i, s i ≫ P.A.hom = 𝟙 _) :
    ∃ T₁ : Subring F, UnramSub iV T₁ ∧
      (∀ z : Over.mk (spMap iV) ⟶ P.A, z ^ k = 1 → ∃ u : Sp T₁ ⟶ P.A.left, spMap T₁.subtype ≫ u = z.left) ∧
      ∀ i, ∃ u : Sp T₁ ⟶ P.A.left, spMap T₁.subtype ≫ u ≫ (mulA P.A k).left = spMap iV ≫ s i := by sorry

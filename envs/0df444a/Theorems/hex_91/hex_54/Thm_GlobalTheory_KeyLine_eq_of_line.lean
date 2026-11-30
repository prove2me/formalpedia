-- Prove2me | Theorems.hex_91.hex_54.Thm_GlobalTheory_KeyLine_eq_of_line
-- name    : GlobalTheory.KeyLine.eq_of_line
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:18:57.680746+00:00
-- url     : https://prove2.me/theorems/91540800-905d-5958-b04a-66d250f181c0
-- title:
--   Key Line: eq of line
-- statement:
--   The Key Line construction uses the eq of line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/MemNonzeroLocusOfVia.lean#L156-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/MemNonzeroLocusOfVia.lean#L156-L211

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyViaIsPullback
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantFromIntersectionUniqueStatement
import Definitions.hex_26.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtensionStatement
import Definitions.hex_e7.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitKoszulInvariantOfFiniteClosedFibreZerosStatement
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusOfVia
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Polynomial TensorProduct
open GlobalTheory GlobalTheory.KeyLine

theorem GlobalTheory.KeyLine.eq_of_line {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (V : ∀ (R : Type) [CommRing R], (K[X] →+* R) → Rˣ → Prop)
    (hmap : ∀ (R R' : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing R'] [IsLocalRing R']
      (ψ : K[X] →+* R) (g : R →+* R') (κ : Rˣ), V R ψ κ → V R' (g.comp ψ) (Units.map g.toMonoidHom κ))
    (huniq : ∀ (L : Type) [Field L] (ψ : K[X] →+* L) (κ κ' : Lˣ), V L ψ κ → V L ψ κ' → κ = κ')
    (hlift : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ψ : K[X] →+* O) (r : O →+* K) (κ : Kˣ),
      RingHom.ker r = IsLocalRing.maximalIdeal O → V K (r.comp ψ) κ →
      ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (j : O →+* O') (r' : O' →+* K)
        (u : O'ˣ), Function.Injective j ∧ r'.comp j = r ∧ V O' (j.comp ψ) u)
    (hunit : ∀ (a : K) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ψ : K[X] →+* O) (r : O →+* K)
      (L : Type) [Field L] (g : O →+* L) (κ : Lˣ) (u : O) (e : ℤ), r.comp ψ = evalRingHom a →
      RingHom.ker r = IsLocalRing.maximalIdeal O → Function.Injective g → V L (g.comp ψ) κ → (κ : L) ^ e = g u →
      e ≠ 0 → IsUnit u)
    {a₀ a₁ : K} {κ₀ κ₁ : Kˣ} (h₀ : V K (evalRingHom a₀) κ₀) (h₁ : V K (evalRingHom a₁) κ₁) : κ₀ = κ₁ := by sorry

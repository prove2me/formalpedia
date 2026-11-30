-- Prove2me | Theorems.hex_ad.hex_49.Thm_UpperTheory_isAffine_isDomain_pullback_standard_opens
-- name    : UpperTheory.isAffine_isDomain_pullback_standard_opens
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:05:27.631838+00:00
-- url     : https://prove2.me/theorems/ad49627d-78e5-5dd5-8acb-7937841a4dca
-- title:
--   Upper Theory: is Affine is Domain pullback standard opens
-- statement:
--   The Upper Theory construction uses the is Affine is Domain pullback standard opens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsAffineIsDomainPullbackStandardOpens.lean#L90-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/IsAffineIsDomainPullbackStandardOpens.lean#L90-L137

import Mathlib
import Definitions.hex_df.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
import Definitions.hex_24.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_StandardChartsLineOne
import Definitions.hex_6d.hex_5c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ProjectiveLineStdOpensBasicOpenGenerators
import Definitions.hex_e7.hex_a8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsIntegralSectionsOfIntegralHomOverAffineChart
import Definitions.hex_83.hex_94.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsAffineIsLocalizationAwayOfRangeEqBasicOpen
import Definitions.hex_2f.hex_a8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsIntegralOfLocalizationCoverUnitProduct
import Definitions.hex_ae.hex_0b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsAffineIsDomainPullbackStandardOpens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing GlobalTheory.EtC UpperTheory.Et LateralTheory.E.t_E2Cut LateralTheory.E.LineOneCut LateralTheory.E.StandardEtaleChartsMultivariableHensel

theorem UpperTheory.isAffine_isDomain_pullback_standard_opens :
    ∀ (A : Type) [CommRing A] {Z U V : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A)), AICSch Z → ∀ (ι₁ : U ⟶ Z) (ι₂ : V ⟶ Z) [IsOpenImmersion ι₁] [IsOpenImmersion ι₂] [IsAffine U] [IsAffine V],
      StdPair p ι₁ ι₂ → IsAffine (pullback ι₁ ι₂) ∧ (Nonempty ↥(pullback ι₁ ι₂) →
        letI : Algebra A Γ(pullback ι₁ ι₂, ⊤) := (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (pullback.fst ι₁ ι₂ ≫ ι₁ ≫ p).appTop).hom).toAlgebra
        IsDomain Γ(pullback ι₁ ι₂, ⊤) ∧ Function.Injective (pullback.fst ι₁ ι₂).appTop.hom ∧ Function.Injective (pullback.snd ι₁ ι₂).appTop.hom ∧
        ∃ T : TC A Γ(pullback ι₁ ι₂, ⊤), T.Int ∧ Roots T.B ∧ Roots T.C ∧ (T.B : Set Γ(pullback ι₁ ι₂, ⊤)) = Set.range (pullback.fst ι₁ ι₂).appTop.hom ∧
          (T.C : Set Γ(pullback ι₁ ι₂, ⊤)) = Set.range (pullback.snd ι₁ ι₂).appTop.hom) := by sorry

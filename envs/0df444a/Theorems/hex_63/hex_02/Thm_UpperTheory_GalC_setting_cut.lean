-- Prove2me | Theorems.hex_63.hex_02.Thm_UpperTheory_GalC_setting_cut
-- name    : UpperTheory.GalC.setting_cut
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:31.493555+00:00
-- url     : https://prove2.me/theorems/6302292c-8fcb-54a2-8ce3-c3bc1ad29a12
-- title:
--   Gal C: setting cut
-- statement:
--   The Gal C construction uses the setting cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/InCongruenceModuleJeReCutTOfRestrict.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/InCongruenceModuleJeReCutTOfRestrict.lean#L29-L37

import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_40.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_InCongruenceModuleJeReCutTOfRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC
open GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices Formalism Formalism.BasicNotions Formalism.MainNotions.N UpperTheory.GalC.Alg
variable {A X Γ : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Group Γ] {n r : ℕ}
  {T : Subalgebra A (X → A)} (S : Set X) {rep : X → (Γ →* GL (Fin n) A)}

theorem UpperTheory.GalC.setting_cut [Nonempty S] {t : ℕ} {Z : Finset X} {Z' : Finset S} (hZ : ∀ y ∈ Z', y.1 ∈ Z)
    {ρ : X → (Γ →* GL (Fin r) A)} {χ : ℕ → (Γ →* Aˣ)} (h : HidaSetting t T Z rep ρ χ) :
    HidaSetting t (cutT T S) Z' (fun y : S => rep y.1) (fun y => ρ y.1) χ := by sorry

-- Prove2me | Theorems.hex_d4.hex_98.Thm_UpperTheory_GalC_isChoice_cut
-- name    : UpperTheory.GalC.isChoice_cut
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:07.138613+00:00
-- url     : https://prove2.me/theorems/d498b93a-a179-55a8-9880-44462480da1d
-- title:
--   Gal C: is Choice cut
-- statement:
--   The Gal C construction uses the is Choice cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/InCongruenceModuleJeReCutTOfRestrict.lean#L39-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/InCongruenceModuleJeReCutTOfRestrict.lean#L39-L49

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

theorem UpperTheory.GalC.isChoice_cut {t : ℕ} {ρ : X → (Γ →* GL (Fin r) A)} {χ : ℕ → (Γ →* Aˣ)} {π : S} {g0 : Γ} {L : ℕ}
    {eB e1 X0 : X → Matrix (Fin n) (Fin n) A} (h : IsChoice t T rep ρ χ π.1 g0 L eB e1 X0) :
    IsChoice t (cutT T S) (fun y : S => rep y.1) (fun y => ρ y.1) χ π g0 L (fun y => eB y.1) (fun y => e1 y.1)
      (fun y => X0 y.1) := by sorry

-- Prove2me | Theorems.hex_4d.hex_75.Thm_UpperTheory_GalC_inRing_cut
-- name    : UpperTheory.GalC.inRing_cut
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:53:44.02515+00:00
-- url     : https://prove2.me/theorems/4d759ddc-2210-5646-93a0-b79909bfbbf8
-- title:
--   Gal C: in Ring cut
-- statement:
--   The Gal C construction uses the in Ring cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/InCongruenceModuleJeReCutTOfRestrict.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/InCongruenceModuleJeReCutTOfRestrict.lean#L15-L20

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

theorem UpperTheory.GalC.inRing_cut {a : X → Matrix (Fin n) (Fin n) A} (h : InRing T rep a) :
    InRing (cutT T S) (fun y : S => rep y.1) (fun y => a y.1) := by sorry

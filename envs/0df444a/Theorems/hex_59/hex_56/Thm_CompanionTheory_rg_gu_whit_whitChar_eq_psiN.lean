-- Prove2me | Theorems.hex_59.hex_56.Thm_CompanionTheory_rg_gu_whit_whitChar_eq_psiN
-- name    : CompanionTheory.rg.gu.whit.whitChar_eq_psiN
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:56:26.740124+00:00
-- url     : https://prove2.me/theorems/595637ae-b4ed-56e6-84f6-b966c0078cd0
-- title:
--   whit: whit Char eq psi N
-- statement:
--   The whit construction uses the whit Char eq psi N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/WhittakerModels/UnipBEqUnipotent.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/WhittakerModels/UnipBEqUnipotent.lean#L21-L31

import Mathlib
import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_94.hex_3b.Def_GroundTheory_AutomorphicForms_ContragredientTranspose
import Definitions.hex_50.hex_09.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_UnipBEqUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open CompanionTheory CompanionTheory.rg CompanionTheory.rg.gu CompanionTheory.rg.gu.whit

theorem CompanionTheory.rg.gu.whit.whitChar_eq_psiN (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (n : ℕ) (u : unipB k (Fin n)) :
    ((whitChar ψ n u : ℂˣ) : ℂ) =
      GroundTheory.Automorphic.Whittaker.psiN (Circle.coeHom.compAddChar ψ) (u : GL (Fin n) k) := by sorry

-- Prove2me | Theorems.hex_51.hex_98.Thm_UpperTheory_TNZ_Grp_P_TzE_step_TzE_of
-- name    : UpperTheory.TNZ.Grp.P_TzE.step_TzE_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:17:40.832249+00:00
-- url     : https://prove2.me/theorems/519851ef-c1f4-503b-94f8-a573a90ec843
-- title:
--   P Tz E: step Tz E of
-- statement:
--   The P Tz E construction uses the step Tz E of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/IsClosedUnipRad.lean#L425-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/IsClosedUnipRad.lean#L425-L430

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_4f.hex_22.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_IsClosedUnipRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open UpperTheory.TNZ.Grp.P_TzE
variable {n : ℕ} (G : Grp k n)
variable {G}
variable (G)

theorem UpperTheory.TNZ.Grp.P_TzE.step_TzE_of (H : Hyp G) : ∀ (ϖ : kˣ), IsUnif ϖ → ∀ m : ℕ, Finite (↥G.NO ⧸ G.zN ϖ m) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V),
      ∀ x ∈ G.Eig π, G.Tz π ϖ m x ∈ G.Eig π := by sorry

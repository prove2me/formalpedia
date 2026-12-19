-- Prove2me | Theorems.hex_a2.hex_e3.Thm_UpperTheory_TNZ_Grp_P_TzE_eig_Tz
-- name    : UpperTheory.TNZ.Grp.P_TzE.eig_Tz
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:04:42.767736+00:00
-- url     : https://prove2.me/theorems/a2e30c42-8467-510c-b944-28c8b654343a
-- title:
--   P Tz E: eig Tz
-- statement:
--   The P Tz E construction uses the eig Tz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/IsClosedUnipRad.lean#L390-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/IsClosedUnipRad.lean#L390-L422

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

theorem UpperTheory.TNZ.Grp.P_TzE.eig_Tz (H : Hyp G) (ϖ : kˣ) (hϖ : IsUnif ϖ) (m : ℕ) [Finite (↥G.NO ⧸ G.zN ϖ m)]
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V)
    (x : V) (hx : x ∈ G.Eig π) : G.Tz π ϖ m x ∈ G.Eig π := by sorry

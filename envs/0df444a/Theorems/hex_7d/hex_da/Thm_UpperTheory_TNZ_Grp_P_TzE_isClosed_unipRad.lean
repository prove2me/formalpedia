-- Prove2me | Theorems.hex_7d.hex_da.Thm_UpperTheory_TNZ_Grp_P_TzE_isClosed_unipRad
-- name    : UpperTheory.TNZ.Grp.P_TzE.isClosed_unipRad
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:40:30.579957+00:00
-- url     : https://prove2.me/theorems/7ddafb39-cfe5-5e91-b79e-81f1694193d6
-- title:
--   P Tz E: is Closed unip Rad
-- statement:
--   The P Tz E construction uses the is Closed unip Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/IsClosedUnipRad.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/IsClosedUnipRad.lean#L18-L34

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

theorem UpperTheory.TNZ.Grp.P_TzE.isClosed_unipRad : IsClosed (unipRad k G.e : Set (GL (Fin n) k)) := by sorry

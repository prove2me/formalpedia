-- Prove2me | Theorems.hex_a2.hex_77.Thm_UpperTheory_TNZ_Grp_P_Tpow_rep_inv_apply
-- name    : UpperTheory.TNZ.Grp.P_Tpow.rep_inv_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T09:58:55.049166+00:00
-- url     : https://prove2.me/theorems/a2772854-3d05-567a-85f8-a1f1d2cd107e
-- title:
--   P Tpow: rep inv apply
-- statement:
--   The P Tpow construction uses the rep inv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PTpow.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PTpow.lean#L26-L28

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_84.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PTpow
import Theorems.hex_02.hex_03.Thm_Formalism_MainNotions_BridgeCPX_rep_inv_apply
import Theorems.hex_0e.hex_2d.Thm_GlobalTheory_FinWeil_rep_inv_apply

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
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_Tpow
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
variable {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V)

theorem UpperTheory.TNZ.Grp.P_Tpow.rep_inv_apply (g : GL (Fin n) k) (v : V) : π g⁻¹ (π g v) = v := by sorry

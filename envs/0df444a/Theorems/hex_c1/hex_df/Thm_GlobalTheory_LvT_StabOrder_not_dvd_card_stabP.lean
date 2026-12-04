-- Prove2me | Theorems.hex_c1.hex_df.Thm_GlobalTheory_LvT_StabOrder_not_dvd_card_stabP
-- name    : GlobalTheory.LvT.StabOrder.not_dvd_card_stabP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:06.451813+00:00
-- url     : https://prove2.me/theorems/c1df524a-43a3-57a5-8832-aadf8c044935
-- title:
--   Stab Order: not dvd card stab P
-- statement:
--   The Stab Order construction uses the not dvd card stab P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NotDvdCardStabilizerForm.lean#L176-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NotDvdCardStabilizerForm.lean#L176-L177

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StabOrder
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
variable {D : D7} {u : D.what₂.Word}

theorem GlobalTheory.LvT.StabOrder.not_dvd_card_stabP {X : Ch D u} (h : StabUnit X) (c : X.fm.clsP) : ¬ X.A.T ∣ Nat.card (X.fm.stabilizer₂ c) := by sorry

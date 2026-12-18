-- Prove2me | Theorems.hex_85.hex_60.Thm_UpperTheory_TNZ_Grp_P_nonint_exists_big
-- name    : UpperTheory.TNZ.Grp.P_nonint.exists_big
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:30:33.55255+00:00
-- url     : https://prove2.me/theorems/8560edfe-82f6-54bf-8f81-93df1e38ca24
-- title:
--   P nonint: exists big
-- statement:
--   The P nonint construction uses the exists big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PNonint.lean#L61-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PNonint.lean#L61-L76

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_67.hex_83.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PNonint
import Theorems.hex_ff.hex_55.Thm_GlobalTheory_Refill_exists_big
import Theorems.hex_d4.hex_fa.Thm_GlobalTheory_ThetaSysOfObj_exists_big
import Theorems.hex_12.hex_da.Thm_GlobalTheory_TorsionLift_exists_big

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
open UpperTheory.TNZ.Grp.P_nonint

theorem UpperTheory.TNZ.Grp.P_nonint.exists_big {n : ℕ} (G : Grp k n) {Y : GL (Fin n) k} (hY : Y ∈ unipRad k G.e)
    (hK : Y ∉ KO k (Fin n)) : ∃ i j, 1 < valuation k ((Y : Matrix (Fin n) (Fin n) k) i j) := by sorry

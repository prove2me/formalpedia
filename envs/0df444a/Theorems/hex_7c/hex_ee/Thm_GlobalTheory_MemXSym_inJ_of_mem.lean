-- Prove2me | Theorems.hex_7c.hex_ee.Thm_GlobalTheory_MemXSym_inJ_of_mem
-- name    : GlobalTheory.MemXSym.inJ_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:18:09.367414+00:00
-- url     : https://prove2.me/theorems/7cee11a2-f4c0-574b-9b10-f8e104ee94a4
-- title:
--   Mem XSym: in J of mem
-- statement:
--   The Mem XSym construction uses the in J of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoarseLast.lean#L48-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoarseLast.lean#L48-L76

import Definitions.hex_b2.hex_3a.Def_Formalism_LocalToGlobal_Columns_LevGSym
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiTopTargetSym
import Definitions.hex_5f.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_JoinForms
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_dd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoarseLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Col
open GlobalTheory GlobalTheory.MemXSym
open Formalism.L2.Forms
variable {κ : Type} [Field κ]

theorem GlobalTheory.MemXSym.inJ_of_mem {n k r t m rS : ℕ} (h : r ≤ n) (hr : r = k + 2 * rS + 1) (ht : 0 < t) (hn : n = r + m * t + 1)
    {M : GL (Fin n) κ} (hM : M ∈ HXmsym κ n k r t m rS h) : InJSym k rS t true (M : Matrix (Fin n) (Fin n) κ) := by sorry

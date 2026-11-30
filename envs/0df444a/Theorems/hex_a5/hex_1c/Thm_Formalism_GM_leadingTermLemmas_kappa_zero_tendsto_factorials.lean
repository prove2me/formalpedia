-- Prove2me | Theorems.hex_a5.hex_1c.Thm_Formalism_GM_leadingTermLemmas_kappa_zero_tendsto_factorials
-- name    : Formalism.GM.leadingTermLemmas.kappa_zero_tendsto_factorials
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:50:00.945657+00:00
-- url     : https://prove2.me/theorems/a51cc4ae-da9a-469e-8144-4aca99e1cd2e
-- title:
--   leading Term Lemmas: kappa zero tendsto factorials
-- statement:
--   The leading Term Lemmas construction uses the kappa zero tendsto factorials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L1438-L1457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L1438-L1457

import Definitions.hex_e3.hex_21.Def_Formalism_MahlerMeasure_HasOrder
import Definitions.hex_de.hex_c1.Def_Formalism_MahlerMeasure_FinalM
import Definitions.hex_73.hex_c5.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_GamLead
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.leadingTermLemmas
open MvPolynomial Finset Formalism.GM Filter Topology

theorem Formalism.GM.leadingTermLemmas.kappa_zero_tendsto_factorials (o z e r : ℕ) :
    Tendsto (fun n : ℕ => kap0 o n z e r) atTop (𝓝 (((z + e).choose e : ℝ) * e.factorial * e.factorial)) := by sorry

-- Prove2me | Theorems.hex_a3.hex_e5.Thm_Formalism_GM_leadingTermLemmas_kill_fSub
-- name    : Formalism.GM.leadingTermLemmas.kill_fSub
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:50:03.183745+00:00
-- url     : https://prove2.me/theorems/a3e53371-d734-4c41-84b2-dbd7bb9fddc4
-- title:
--   leading Term Lemmas: kill f Sub
-- statement:
--   The leading Term Lemmas construction uses the kill f Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L1106-L1121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L1106-L1121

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
open MvPolynomial Finset Formalism.GM
variable {K : Type} [Field K] {N r : ℕ} (LL : M.Letters (N + 1)) (ρ : Fin r)

theorem Formalism.GM.leadingTermLemmas.kill_fSub (x : Fin (N + 1) × Fin r) :
    kill (K := K) (Pη ρ) (fSub K LL ρ x) = X (Fin.last (N + 1), ρ) * X (cs' x) := by sorry

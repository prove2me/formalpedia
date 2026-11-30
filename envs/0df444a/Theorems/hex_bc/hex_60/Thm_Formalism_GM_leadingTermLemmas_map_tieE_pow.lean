-- Prove2me | Theorems.hex_bc.hex_60.Thm_Formalism_GM_leadingTermLemmas_map_tieE_pow
-- name    : Formalism.GM.leadingTermLemmas.map_tieE_pow
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T22:50:50.172869+00:00
-- url     : https://prove2.me/theorems/bc60d1dc-297a-4797-8684-179c4d013be0
-- title:
--   leading Term Lemmas: map tie E pow
-- statement:
--   The leading Term Lemmas construction uses the map tie E pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L1753-L1757
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L1753-L1757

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
variable (K : Type) [Field K] [CharZero K]
local notation "ι" => algebraMap ℚ K
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (w e : Fin r → σ)

theorem Formalism.GM.leadingTermLemmas.map_tieE_pow (j : ℕ) (g : MvPolynomial σ ℚ) :
    map ι ((tieE w e ^ j) g) = (tieE w e ^ j) (map ι g) := by sorry

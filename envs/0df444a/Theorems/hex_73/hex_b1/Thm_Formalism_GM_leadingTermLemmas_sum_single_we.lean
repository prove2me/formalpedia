-- Prove2me | Theorems.hex_73.hex_b1.Thm_Formalism_GM_leadingTermLemmas_sum_single_we
-- name    : Formalism.GM.leadingTermLemmas.sum_single_we
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:53:13.413879+00:00
-- url     : https://prove2.me/theorems/73b17a17-ac94-4ccd-844c-f41c664d2759
-- title:
--   leading Term Lemmas: sum single we
-- statement:
--   The leading Term Lemmas construction uses the sum single we property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L194-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L194-L195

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
variable {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] {r : ℕ} {w e : Fin r → σ}
variable (hw : Function.Injective w) (he : Function.Injective e) (hwe : ∀ c d, w c ≠ e d)
include hw he hwe

theorem Formalism.GM.leadingTermLemmas.sum_single_we (c : Fin r) : (∑ c', (Finsupp.single (w c) 1 : σ →₀ ℕ) (e c')) = 0 := by sorry

-- Prove2me | Theorems.hex_b0.hex_84.Thm_P2M_Formalism_GM_leadingTermLemmas_fk_eq_sum__ccda5f8d9f20
-- name    : P2M_Formalism_GM_leadingTermLemmas_fk_eq_sum__ccda5f8d9f20
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:20:19.047899+00:00
-- url     : https://prove2.me/theorems/b0849452-583e-496f-80ab-cc2f42259296
-- title:
--   P2 M Formalism GM leading Term Lemmas fk eq sum  ccda5f8d9f20: P2 M Formalism GM leading Term Lemmas fk eq sum  ccda5f8d9f20
-- statement:
--   The P2 M Formalism GM leading Term Lemmas fk eq sum  ccda5f8d9f20 construction uses the P2 M Formalism GM leading Term Lemmas fk eq sum  ccda5f8d9f20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L38-L44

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
open MvPolynomial Finset
variable {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ]

theorem P2M_Formalism_GM_leadingTermLemmas_fk_eq_sum__ccda5f8d9f20 (F G : MvPolynomial σ K) (s : Finset (σ →₀ ℕ)) (h : G.support ⊆ s) :
    fk F G = ∑ m ∈ s, F.coeff m * G.coeff m * wf m := by sorry

alias «Formalism».«GM».«leadingTermLemmas».«fk_eq_sum'» := P2M_Formalism_GM_leadingTermLemmas_fk_eq_sum__ccda5f8d9f20

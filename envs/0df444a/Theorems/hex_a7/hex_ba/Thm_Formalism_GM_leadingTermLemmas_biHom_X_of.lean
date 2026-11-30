-- Prove2me | Theorems.hex_a7.hex_ba.Thm_Formalism_GM_leadingTermLemmas_biHom_X_of
-- name    : Formalism.GM.leadingTermLemmas.biHom_X_of
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:51:19.499794+00:00
-- url     : https://prove2.me/theorems/a7bae18d-fa17-4b46-8046-323355003ec2
-- title:
--   leading Term Lemmas: bi Hom X of
-- statement:
--   The leading Term Lemmas construction uses the bi Hom X of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L810-L817
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L810-L817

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
variable {K σ : Type} [Field K] [DecidableEq σ] {r : ℕ} {w e : Fin r → σ}

theorem Formalism.GM.leadingTermLemmas.biHom_X_of (v : σ) {a b : ℕ} (ha : (∑ c, (Finsupp.single v 1 : σ →₀ ℕ) (w c)) = a)
    (hb : (∑ c, (Finsupp.single v 1 : σ →₀ ℕ) (e c)) = b) : BiHom w e a b (X v : MvPolynomial σ K) := by sorry

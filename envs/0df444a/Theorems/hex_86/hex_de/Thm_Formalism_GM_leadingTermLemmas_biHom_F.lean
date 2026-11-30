-- Prove2me | Theorems.hex_86.hex_de.Thm_Formalism_GM_leadingTermLemmas_biHom_F
-- name    : Formalism.GM.leadingTermLemmas.biHom_F
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:51:18.670699+00:00
-- url     : https://prove2.me/theorems/86deb9b6-8202-4b91-aa12-65ca59f12a4e
-- title:
--   leading Term Lemmas: bi Hom F
-- statement:
--   The leading Term Lemmas construction uses the bi Hom F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L268-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/MahlerMeasure/MahlerMeasureProofs/GamLead.lean#L268-L275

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

theorem Formalism.GM.leadingTermLemmas.biHom_F {a b : ℕ} {u : MvPolynomial σ K} (hu : BiHom w e a b u) :
    BiHom w e (a - 1) (b - 1) (tieF w e u) ∧ (a = 0 ∨ b = 0 → tieF w e u = 0) := by sorry

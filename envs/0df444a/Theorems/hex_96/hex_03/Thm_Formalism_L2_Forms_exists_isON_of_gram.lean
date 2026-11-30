-- Prove2me | Theorems.hex_96.hex_03.Thm_Formalism_L2_Forms_exists_isON_of_gram
-- name    : Formalism.L2.Forms.exists_isON_of_gram
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:32:04.967348+00:00
-- url     : https://prove2.me/theorems/9603b3c1-9e2f-51db-9f8b-eb4a95ecfeb5
-- title:
--   Forms: exists is ON of gram
-- statement:
--   The Forms construction uses the exists is ON of gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FramesLemmas.lean#L50-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FramesLemmas.lean#L50-L64

import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
variable {ι : Type} [Fintype ι] {n : ℕ} {G : ι → Matrix (Fin n) (Fin n) ℂ}
variable {E : Type} [Field E]

theorem Formalism.L2.Forms.exists_isON_of_gram (σ : E →+* E) (emb : ι → E →+* ℂ) (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x))
    (J : Matrix (Fin n) (Fin n) E) (C : GL (Fin n) E) (hC : cT σ C.1 * C.1 = J) :
    ∃ o : Frames (gramC J emb), o.IsON := by sorry

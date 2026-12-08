-- Prove2me | Theorems.hex_8e.hex_7d.Thm_Formalism_L2_Col_GSD_Ev_exists_emb_iff
-- name    : Formalism.L2.Col.GSD.Ev.exists_emb_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:39:14.815918+00:00
-- url     : https://prove2.me/theorems/8e7df9e0-9498-5a2f-be70-c0a88fbccaf2
-- title:
--   Ev: exists emb iff
-- statement:
--   The Ev construction uses the exists emb iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValRat.lean#L35-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValRat.lean#L35-L52

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)

theorem Formalism.L2.Col.GSD.Ev.exists_emb_iff (h : S.Ok) (φ : S.Cl → E.Y → ℂ) :
    (∃ x, E.emb x = φ) ↔ φ ∈ E.Fi ∧ ∀ c, ∃ v : S.V, φ c = E.ev v := by sorry

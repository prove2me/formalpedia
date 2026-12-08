-- Prove2me | Theorems.hex_7f.hex_7b.Thm_Formalism_L2_Col_GSD_Ev_mem_Fi_of_invAt
-- name    : Formalism.L2.Col.GSD.Ev.mem_Fi_of_invAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:45:00.349292+00:00
-- url     : https://prove2.me/theorems/7f7b0da9-2a53-5a33-a6ab-d9ab6a065a3e
-- title:
--   Ev: mem Fi of inv At
-- statement:
--   The Ev construction uses the mem Fi of inv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L91-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L91-L130

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)

theorem Formalism.L2.Col.GSD.Ev.mem_Fi_of_invAt (h : S.Ok) {F : S.Cl → E.Y → ℂ} (hF : E.InvAt F) : F ∈ E.Fi := by sorry

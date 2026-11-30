-- Prove2me | Theorems.hex_8f.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_thLinkLe_of_tied
-- name    : Formalism.L2.GlobalTheoryTheory.thLinkLe_of_tied
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:27:56.410864+00:00
-- url     : https://prove2.me/theorems/8fa6597c-da5a-558e-996f-317fcf30dbda
-- title:
--   Global Theory Theory: th Link Le of tied
-- statement:
--   The Global Theory Theory construction uses the th Link Le of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LinkTiesTh.lean#L77-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LinkTiesTh.lean#L77-L93

import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesOm
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory NumberField

theorem Formalism.L2.GlobalTheoryTheory.thLinkLe_of_tied {D : D7} {δ : ℂ} {e : TaylorLogMetric.FamE D} (h : ThetaCompatible D δ e) (hp : ThPow D δ e)
    (hne : ∀ u i, i ≤ D.R.m → Nonempty ((D.mem u).C.cls i)) : ThLinkLe D (TaylorLogMetric.tor0 D D.host.ccK δ) e := by sorry

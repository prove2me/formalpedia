-- Prove2me | Theorems.hex_7f.hex_9b.Thm_Formalism_L2_Col_brp_aeval_scale_rename
-- name    : Formalism.L2.Col.brp_aeval_scale_rename
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:51:49.081237+00:00
-- url     : https://prove2.me/theorems/7f9b0066-7b80-5f76-834e-76c5beb770e5
-- title:
--   Col: brp aeval scale rename
-- statement:
--   The Col construction uses the brp aeval scale rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean#L83-L88

import Mathlib
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable (K : Type) [Field K] {n : ℕ}

theorem Formalism.L2.Col.brp_aeval_scale_rename {σ τ : Type} (f : σ → τ) (t : K) (Q : MvPolynomial σ K) :
    aeval (fun v => C t * X v) (rename f Q) = rename f (aeval (fun v => C t * X v) Q) := by sorry

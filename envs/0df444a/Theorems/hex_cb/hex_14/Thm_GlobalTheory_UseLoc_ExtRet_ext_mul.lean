-- Prove2me | Theorems.hex_cb.hex_14.Thm_GlobalTheory_UseLoc_ExtRet_ext_mul
-- name    : GlobalTheory.UseLoc.ExtRet.ext_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:20:13.344763+00:00
-- url     : https://prove2.me/theorems/cb144f37-8ea5-5c0d-b340-b8944c1b621f
-- title:
--   Ext Ret: ext mul
-- statement:
--   The Ext Ret construction uses the ext mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFieldExtensionOfIntegralRetraction.lean#L69-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFieldExtensionOfIntegralRetraction.lean#L69-L90

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFieldExtensionOfIntegralRetraction
import Theorems.hex_b7.hex_ad.Thm_GlobalTheory_AutFunCounterexample_ext_mul
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N Formalism.BasicNotions.Loc GlobalTheory.UseLoc
noncomputable section
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.ExtRet
variable {l : ℕ} [Fact l.Prime] {LL LL' : FinExt l}

theorem GlobalTheory.UseLoc.ExtRet.ext_mul (h : LL.1 ≤ LL'.1) (r : ↥(OL LL') →+ ↥(OL LL))
    (hr : ∀ (a : ↥(OL LL)) (x : ↥(OL LL')), r (incO h a * x) = a * r x) (a : LL.1) (x : LL'.1) :
    ext r (IntermediateField.inclusion h a * x) = a * ext r x := by sorry

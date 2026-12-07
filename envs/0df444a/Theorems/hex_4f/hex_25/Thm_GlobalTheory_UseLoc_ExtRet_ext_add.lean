-- Prove2me | Theorems.hex_4f.hex_25.Thm_GlobalTheory_UseLoc_ExtRet_ext_add
-- name    : GlobalTheory.UseLoc.ExtRet.ext_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:23:26.267775+00:00
-- url     : https://prove2.me/theorems/4f250687-f1ea-58d8-b378-0d1e7f939ef7
-- title:
--   Ext Ret: ext add
-- statement:
--   The Ext Ret construction uses the ext add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFieldExtensionOfIntegralRetraction.lean#L53-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFieldExtensionOfIntegralRetraction.lean#L53-L67

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFieldExtensionOfIntegralRetraction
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

theorem GlobalTheory.UseLoc.ExtRet.ext_add (h : LL.1 ≤ LL'.1) (r : ↥(OL LL') →+ ↥(OL LL))
    (hr : ∀ (a : ↥(OL LL)) (x : ↥(OL LL')), r (incO h a * x) = a * r x) (x₁ x₂ : LL'.1) :
    ext r (x₁ + x₂) = ext r x₁ + ext r x₂ := by sorry

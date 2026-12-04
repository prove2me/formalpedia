-- Prove2me | Theorems.hex_4d.hex_41.Thm_GlobalTheory_DivPtLocal_Count_red_surjective
-- name    : GlobalTheory.DivPtLocal.Count.red_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:23:59.560417+00:00
-- url     : https://prove2.me/theorems/4d41bce8-5d8e-5554-9476-a3de901be9f5
-- title:
--   Count: red surjective
-- statement:
--   The Count construction uses the red surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLocalMatrixDivisionPointQuotient.lean#L32-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardLocalMatrixDivisionPointQuotient.lean#L32-L47

import Mathlib
import Definitions.hex_26.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsIotaAt
import Definitions.hex_f5.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLocalMatrixDivisionPointQuotient
import Theorems.hex_66.hex_e3.Thm_GlobalTheory_Orb_SplitAt_red_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.DivPtLocal GlobalTheory.DivPtLocal.Count
variable {E : Type} [Field E] [NumberField E] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.DivPtLocal.Count.red_surjective {N : ℕ} (hN : 0 < N) (m n : ℕ) : Function.Surjective (red w N m n) := by sorry

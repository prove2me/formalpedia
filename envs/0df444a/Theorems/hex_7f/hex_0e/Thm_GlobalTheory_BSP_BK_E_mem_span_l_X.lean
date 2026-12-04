-- Prove2me | Theorems.hex_7f.hex_0e.Thm_GlobalTheory_BSP_BK_E_mem_span_l_X
-- name    : GlobalTheory.BSP.BK.E_mem_span_l_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:29:04.971372+00:00
-- url     : https://prove2.me/theorems/7f0eabd2-2b89-55d0-8648-d422ef8456af
-- title:
--   BK: E mem span l X
-- statement:
--   The BK construction uses the E mem span l X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinMemIdealPowOfXPowMulMem.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinMemIdealPowOfXPowMulMem.lean#L34-L40

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_d1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinMemIdealPowOfXPowMulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.BK
variable {l : ℕ} [Fact l.Prime] {K : FinExt l}

theorem GlobalTheory.BSP.BK.E_mem_span_l_X (bk : BK K) : bk.E ∈ Ideal.span {(l : bk.S)} ⊔ Ideal.span {(X : bk.S)} := by sorry

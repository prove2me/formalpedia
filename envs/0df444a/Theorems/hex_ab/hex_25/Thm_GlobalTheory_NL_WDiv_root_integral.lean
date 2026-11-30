-- Prove2me | Theorems.hex_ab.hex_25.Thm_GlobalTheory_NL_WDiv_root_integral
-- name    : GlobalTheory.NL.WDiv.root_integral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T14:02:57.151996+00:00
-- url     : https://prove2.me/theorems/ab25d1f4-9167-5c26-a768-593ffaf84b79
-- title:
--   WDiv: root integral
-- statement:
--   The WDiv construction uses the root integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachWeierstrassTestAndDensity.lean#L266-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachWeierstrassTestAndDensity.lean#L266-L268

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_44.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdPrimePowDvd
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WDiv

theorem GlobalTheory.NL.WDiv.root_integral {l : ℕ} [Fact l.Prime] (LL : FinExt l) {ζ : ↥LL.1} {N : ℕ} (hN : 0 < N)
    (h : ζ ^ N = 1) : ∃ μ : ↥(OL LL), algebraMap ↥(OL LL) ↥LL.1 μ = ζ := by sorry

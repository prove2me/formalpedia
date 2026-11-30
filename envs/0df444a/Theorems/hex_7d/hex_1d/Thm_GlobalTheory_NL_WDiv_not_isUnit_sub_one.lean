-- Prove2me | Theorems.hex_7d.hex_1d.Thm_GlobalTheory_NL_WDiv_not_isUnit_sub_one
-- name    : GlobalTheory.NL.WDiv.not_isUnit_sub_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:31:43.007802+00:00
-- url     : https://prove2.me/theorems/7d1d6919-0007-5f76-8a26-caf68c916098
-- title:
--   WDiv: not is Unit sub one
-- statement:
--   The WDiv construction uses the not is Unit sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachWeierstrassTestAndDensity.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachWeierstrassTestAndDensity.lean#L55-L65

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_44.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdPrimePowDvd
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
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
variable {O : Type} [CommRing O] {L : Type} [Field L] [Algebra O L]

theorem GlobalTheory.NL.WDiv.not_isUnit_sub_one [IsLocalRing O] {l : ℕ} (hp : l.Prime) (hl : ¬ IsUnit (l : O)) {μ : O} {j : ℕ}
    (hμ : μ ^ l ^ j = 1) : ¬ IsUnit (μ - 1) := by sorry

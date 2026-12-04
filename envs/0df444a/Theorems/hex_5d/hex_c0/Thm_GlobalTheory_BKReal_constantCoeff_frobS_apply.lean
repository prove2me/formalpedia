-- Prove2me | Theorems.hex_5d.hex_c0.Thm_GlobalTheory_BKReal_constantCoeff_frobS_apply
-- name    : GlobalTheory.BKReal.constantCoeff_frobS_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:18:14.889496+00:00
-- url     : https://prove2.me/theorems/5dc035b3-0b96-5c31-9d59-c4677865ebc0
-- title:
--   BKReal: constant Coeff frob S apply
-- statement:
--   The BKReal construction uses the constant Coeff frob S apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EisensteinDistinguishedPowerSeriesAdicComplete.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EisensteinDistinguishedPowerSeriesAdicComplete.lean#L9-L13

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_65.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinDistinguishedPowerSeriesAdicComplete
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
open GlobalTheory GlobalTheory.BKReal

theorem GlobalTheory.BKReal.constantCoeff_frobS_apply (l : ℕ) [Fact l.Prime] (a : ℕ) [NeZero a] (p : (Wq l a)⟦X⟧) :
    constantCoeff (frobS l a p) = sigma l a (constantCoeff p) := by sorry

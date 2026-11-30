-- Prove2me | Theorems.hex_a3.hex_33.Thm_GlobalTheory_NL_WDiv_test
-- name    : GlobalTheory.NL.WDiv.test
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:35:30.180376+00:00
-- url     : https://prove2.me/theorems/a3330ed7-3537-5abc-ab2b-f3c439ce7be2
-- title:
--   WDiv: test
-- statement:
--   The WDiv construction uses the test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachWeierstrassTestAndDensity.lean#L67-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachWeierstrassTestAndDensity.lean#L67-L79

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
variable {O : Type} [CommRing O] {L : Type} [Field L] [Algebra O L]

theorem GlobalTheory.NL.WDiv.test [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [IsFractionRing O L] (S : Finset O) (hS : ∀ μ ∈ S, ¬ IsUnit (μ - 1))
    (ev : O → (PowerSeries O →ₐ[O] PowerSeries L))
    (hev : ∀ μ ∈ S, ∃ w : PowerSeries L, IsUnit w ∧
      ev μ PowerSeries.X = PowerSeries.C (algebraMap O L (μ - 1)) + PowerSeries.X * w)
    (k : ℕ) (a : PowerSeries O) (ha : ∀ μ ∈ S, PowerSeries.X ^ k ∣ ev μ a) :
    (∏ μ ∈ S, (1 + PowerSeries.X - PowerSeries.C μ)) ^ k ∣ a := by sorry

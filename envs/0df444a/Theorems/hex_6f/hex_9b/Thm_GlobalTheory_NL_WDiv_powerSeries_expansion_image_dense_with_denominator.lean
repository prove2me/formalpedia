-- Prove2me | Theorems.hex_6f.hex_9b.Thm_GlobalTheory_NL_WDiv_powerSeries_expansion_image_dense_with_denominator
-- name    : GlobalTheory.NL.WDiv.powerSeries_expansion_image_dense_with_denominator
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:14:25.788031+00:00
-- url     : https://prove2.me/theorems/6f9ba1bf-ad18-515d-afad-e9beaaf6f870
-- title:
--   WDiv: power Series expansion image dense with denominator
-- statement:
--   The WDiv construction uses the power Series expansion image dense with denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachWeierstrassTestAndDensity.lean#L19-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachWeierstrassTestAndDensity.lean#L19-L41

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

theorem GlobalTheory.NL.WDiv.powerSeries_expansion_image_dense_with_denominator [IsDomain O] [IsFractionRing O L] (ev : PowerSeries O →ₐ[O] PowerSeries L) (x : O)
    {w : PowerSeries L} (hw : IsUnit w)
    (hev : ev PowerSeries.X = PowerSeries.C (algebraMap O L x) + PowerSeries.X * w) (m : ℕ) :
    ∀ f : PowerSeries L, ∃ (a : PowerSeries O) (d : O), d ≠ 0 ∧
      PowerSeries.X ^ m ∣ ev a - PowerSeries.C (algebraMap O L d) * f := by sorry

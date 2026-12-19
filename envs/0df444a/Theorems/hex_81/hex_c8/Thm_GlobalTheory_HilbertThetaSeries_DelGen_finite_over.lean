-- Prove2me | Theorems.hex_81.hex_c8.Thm_GlobalTheory_HilbertThetaSeries_DelGen_finite_over
-- name    : GlobalTheory.HilbertThetaSeries.DelGen.finite_over
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:59:48.769938+00:00
-- url     : https://prove2.me/theorems/81c80876-d94c-57f6-b126-1f4d8268b1b3
-- title:
--   Del Gen: finite over
-- statement:
--   The Del Gen construction uses the finite over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsDifferentGeneratorTotallyPositiveTranslate.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsDifferentGeneratorTotallyPositiveTranslate.lean#L27-L33

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_b5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTotallyPositiveApproxAtFinitePlaces
import Definitions.hex_b0.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsDifferentGeneratorTotallyPositiveTranslate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_80.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_Arith_finite_over
import Theorems.hex_0d.hex_6a.Thm_Formalism_L2_SG_TypedSets_finite_over
import Theorems.hex_ba.hex_96.Thm_GlobalTheory_ChosenPrimes_finite_over
import Theorems.hex_64.hex_95.Thm_GlobalTheory_GoodLatCompare_finite_over
import Theorems.hex_0f.hex_ae.Thm_GlobalTheory_HilbertRecip_finite_over
import Theorems.hex_39.hex_89.Thm_GlobalTheory_Mem_PsiExist_finite_over
import Theorems.hex_8e.hex_f5.Thm_GlobalTheory_Refill_finite_over
import Theorems.hex_f5.hex_61.Thm_P2M_Formalism_BasicNotions_Examples__NZ_finite_over_5b22eb9ff9db
import Theorems.hex_24.hex_dc.Thm_PI_UnitaryGroupMassFormula_ScXuExists_Gl_finite_over

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.DelGen
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HilbertThetaSeries.DelGen.finite_over (p : ℕ) (hp : p ≠ 0) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)), ∀ w, w ∈ T ↔ ((p : ℕ) : 𝓞 F) ∈ w.asIdeal := by sorry

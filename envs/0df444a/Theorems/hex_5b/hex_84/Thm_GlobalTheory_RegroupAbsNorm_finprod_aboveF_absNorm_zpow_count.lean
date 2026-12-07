-- Prove2me | Theorems.hex_5b.hex_84.Thm_GlobalTheory_RegroupAbsNorm_finprod_aboveF_absNorm_zpow_count
-- name    : GlobalTheory.RegroupAbsNorm.finprod_aboveF_absNorm_zpow_count
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:02.61304+00:00
-- url     : https://prove2.me/theorems/5b8491e3-635e-576d-b925-6c72f77513f6
-- title:
--   Regroup Abs Norm: finprod above F abs Norm zpow count
-- statement:
--   The Regroup Abs Norm construction uses the finprod above F abs Norm zpow count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormProductOverPlaces.lean#L19-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormProductOverPlaces.lean#L19-L51

import Mathlib
import Definitions.hex_ff.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightSmulInvariant
import Definitions.hex_c4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsEvEqProdNormZpow
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_1e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormProductOverPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RegroupAbsNorm

theorem GlobalTheory.RegroupAbsNorm.finprod_aboveF_absNorm_zpow_count : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (I : FractionalIdeal (𝓞 E)⁰ E), I ≠ 0 →
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), ∏ w ∈ Formalism.L2.Host.aboveF (L := E) F v,
        (Ideal.absNorm w.asIdeal : ℝ) ^ FractionalIdeal.count E w I = (FractionalIdeal.absNorm I : ℝ) := by sorry

-- Prove2me | Theorems.hex_be.hex_67.Thm_UpperTheory_finiteDimensional_eigenspace_inf_fixed_compactOpen
-- name    : UpperTheory.finiteDimensional_eigenspace_inf_fixed_compactOpen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T02:12:21.150485+00:00
-- url     : https://prove2.me/theorems/be679b3f-82ee-5035-9e59-728c8169952d
-- title:
--   Upper Theory: finite Dimensional eigenspace inf fixed compact Open
-- statement:
--   The Upper Theory construction uses the finite Dimensional eigenspace inf fixed compact Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/FiniteDimensionalEigenspaceInfFixedCompactOpen.lean#L8-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/FiniteDimensionalEigenspaceInfFixedCompactOpen.lean#L8-L52

import Definitions.hex_e6.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OfinProd
import Definitions.hex_69.hex_43.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_EigAdm
import Definitions.hex_55.hex_2c.Def_Development_AutomorphicArithmetic_TwistedTraces_FiniteDimensionalEigenspaceInfFixedCompactOpen
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM UpperTheory.ConvolutionTheory.C
open scoped Classical

theorem UpperTheory.finiteDimensional_eigenspace_inf_fixed_compactOpen :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n → ∀ (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
        (V : Submodule ℂ (LL μ)) (a : TI K n) (x : ℝ) (r : ℕ) (w : Fin r → Pl K), IsSummand μ V → x ≠ 0 → Function.Injective w →
        ∀ U : ∀ i, Subgroup (Gw n (w i)), (∀ i, CO (U i)) →
          FiniteDimensional ℂ ↥((eigIn V (Oinf μ ν a) x ⊓ sphOff μ (Finset.univ.image w)) ⊓ ⨅ i, fixL μ (w i) (U i)) := by sorry

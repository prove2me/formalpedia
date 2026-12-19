-- Prove2me | Theorems.hex_9a.hex_ef.Thm_UpperTheory_schwartzBruhat_row_lintegral_abs_pow_bounded
-- name    : UpperTheory.schwartzBruhat_row_lintegral_abs_pow_bounded
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:08:33.882678+00:00
-- url     : https://prove2.me/theorems/9aefdc3e-f4fc-50a7-b4ba-56652cb2cb66
-- title:
--   Upper Theory: schwartz Bruhat row lintegral abs pow bounded
-- statement:
--   The Upper Theory construction uses the schwartz Bruhat row lintegral abs pow bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/SchwartzBruhatRowLintegralAbsPowBounded.lean#L69-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/SchwartzBruhatRowLintegralAbsPowBounded.lean#L69-L118

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_f0.hex_2a.Def_Development_AutomorphicArithmetic_WhittakerHecke_LintegralIdeleRatPolyDecayMulNormRpowLtTop
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_bf.hex_70.Def_Development_AutomorphicArithmetic_WhittakerHecke_SchwartzBruhatRowLintegralAbsPowBounded
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical ENNReal NNReal
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)

theorem UpperTheory.schwartzBruhat_row_lintegral_abs_pow_bounded :
    ∀ Φ ∈ schwartzBruhatPi ℚ (Fin 2), ∀ e : ℝ, 1 < e → ∃ C : ℝ≥0, ∀ k ∈ KK ℚ,
        ∫⁻ z : IdeleGroup ℚ, ‖Φ fun j => ((z : (A ℚ)ˣ) : A ℚ) * row k j‖ₑ * ENNReal.ofReal (ab z ^ e) ∂(ideleMeasure ℚ) ≤ C := by sorry

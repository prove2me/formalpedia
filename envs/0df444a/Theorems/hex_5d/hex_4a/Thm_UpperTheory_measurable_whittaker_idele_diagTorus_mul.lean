-- Prove2me | Theorems.hex_5d.hex_4a.Thm_UpperTheory_measurable_whittaker_idele_diagTorus_mul
-- name    : UpperTheory.measurable_whittaker_idele_diagTorus_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:12:12.151769+00:00
-- url     : https://prove2.me/theorems/5d4a6713-a6b9-5f8c-aaa6-24ec64abeca3
-- title:
--   Upper Theory: measurable whittaker idele diag Torus mul
-- statement:
--   The Upper Theory construction uses the measurable whittaker idele diag Torus mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/MeasurableWhittakerIdeleDiagTorusMul.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/MeasurableWhittakerIdeleDiagTorusMul.lean#L18-L30

import Definitions.hex_55.hex_69.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_Aa
import Definitions.hex_5d.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_ContMkE
import Definitions.hex_3c.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_ContinuousEntry
import Definitions.hex_a2.hex_cd.Def_Development_AutomorphicArithmetic_WhittakerHecke_MeasurableWhittakerIdeleDiagTorusMul
import Theorems.hex_70.hex_52.Thm_P2M_UpperTheory_ConvolutionTheory_R2_Pp_cont___6e0d9ac36422
import Theorems.hex_98.hex_68.Thm_UpperTheory_ConvolutionTheory_R2_Pp_cont_n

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

theorem UpperTheory.measurable_whittaker_idele_diagTorus_mul :
    ∀ (E : Type) [Field E] [NumberField E] (D : Dat ℚ E) (ω : HChar ℚ) (φ : GL (Fin 2) (A E) → ℂ), admitted D ω φ →
        Measurable (fun p : IdeleGroup ℚ × G1 ℚ => Wo D φ (em E (aE p.1 * gl p.2))) := by sorry

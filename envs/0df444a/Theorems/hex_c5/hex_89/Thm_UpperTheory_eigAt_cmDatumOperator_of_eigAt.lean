-- Prove2me | Theorems.hex_c5.hex_89.Thm_UpperTheory_eigAt_cmDatumOperator_of_eigAt
-- name    : UpperTheory.eigAt_cmDatumOperator_of_eigAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T01:10:53.889841+00:00
-- url     : https://prove2.me/theorems/c589fc77-3fc4-5af5-aa5e-7b262219fbd8
-- title:
--   Upper Theory: eig At cm Datum Operator of eig At
-- statement:
--   The Upper Theory construction uses the eig At cm Datum Operator of eig At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/EigAtCmDatumOperatorOfEigAt.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/EigAtCmDatumOperatorOfEigAt.lean#L13-L31

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_5d.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_ContMkE
import Definitions.hex_66.hex_26.Def_Development_AutomorphicArithmetic_WhittakerHecke_EigAtCmDatumOperatorOfEigAt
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
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder

theorem UpperTheory.eigAt_cmDatumOperator_of_eigAt :
    ∀ (E : Type) [Field E] [NumberField E] (D : Dat ℚ E) (φ : GL (Fin 2) (A E) → ℂ) (w : H.P E) (B : Multiset ℂˣ), Continuous φ → EigAt w B φ → EigAt w B (Wo D φ) := by sorry

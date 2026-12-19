-- Prove2me | Theorems.hex_59.hex_d9.Thm_UpperTheory_exists_good_character_of_inert_CMDatum
-- name    : UpperTheory.exists_good_character_of_inert_CMDatum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:03:28.036764+00:00
-- url     : https://prove2.me/theorems/59d937be-190f-5539-8d0d-0260685316bd
-- title:
--   Upper Theory: exists good character of inert CMDatum
-- statement:
--   The Upper Theory construction uses the exists good character of inert CMDatum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsGoodCharacterOfInertCMDatum.lean#L11-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsGoodCharacterOfInertCMDatum.lean#L11-L60

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_85.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SgLaws
import Definitions.hex_f2.hex_6f.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsGoodCharacterOfInertCMDatum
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

theorem UpperTheory.exists_good_character_of_inert_CMDatum :
    ∀ (E : Type) [Field E] [NumberField E] (D : Dat ℚ E) (v : H.P ℚ) (w : H.P E), H.Gd D.δ v → H.Inert D v w →
          ∃ χ : H.Kv w → ℂ, H.Good χ ∧ ∀ x, ∃ u t, H.sg w x = D.mkE u t ∧ ψ (-t) = χ x := by sorry

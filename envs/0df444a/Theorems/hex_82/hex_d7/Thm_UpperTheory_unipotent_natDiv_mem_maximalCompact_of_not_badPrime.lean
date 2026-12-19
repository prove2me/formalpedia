-- Prove2me | Theorems.hex_82.hex_d7.Thm_UpperTheory_unipotent_natDiv_mem_maximalCompact_of_not_badPrime
-- name    : UpperTheory.unipotent_natDiv_mem_maximalCompact_of_not_badPrime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:05:43.025483+00:00
-- url     : https://prove2.me/theorems/82d7de66-2d12-51ef-b0e1-76fcdf247739
-- title:
--   Upper Theory: unipotent nat Div mem maximal Compact of not bad Prime
-- statement:
--   The Upper Theory construction uses the unipotent nat Div mem maximal Compact of not bad Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/UnipotentNatDivMemMaximalCompactOfNotBadPrime.lean#L75-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/UnipotentNatDivMemMaximalCompactOfNotBadPrime.lean#L75-L85

import Definitions.hex_ef.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_XgDefs
import Definitions.hex_16.hex_c4.Def_Development_AutomorphicArithmetic_WhittakerHecke_UnipotentNatDivMemMaximalCompactOfNotBadPrime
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.Xg
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder

theorem UpperTheory.unipotent_natDiv_mem_maximalCompact_of_not_badPrime :
    ∀ (E : Type) [Field E] [NumberField E] (D : Dat ℚ E) (L a : ℕ) (w : H.P E), ¬ Bad L (w.under (𝓞 ℚ)) → Valued.v (H.cp w (rt D.θ)) ≤ 1 → H.KAt w (nu D ((a : A ℚ) * iota L)) := by sorry

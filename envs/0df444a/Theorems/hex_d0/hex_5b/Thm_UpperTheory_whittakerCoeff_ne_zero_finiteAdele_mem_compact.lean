-- Prove2me | Theorems.hex_d0.hex_5b.Thm_UpperTheory_whittakerCoeff_ne_zero_finiteAdele_mem_compact
-- name    : UpperTheory.whittakerCoeff_ne_zero_finiteAdele_mem_compact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:11:49.40905+00:00
-- url     : https://prove2.me/theorems/d05bc849-4c90-5a3c-bc45-e12c28100d7f
-- title:
--   Upper Theory: whittaker Coeff ne zero finite Adele mem compact
-- statement:
--   The Upper Theory construction uses the whittaker Coeff ne zero finite Adele mem compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/WhittakerCoeffNeZeroFiniteAdeleMemCompact.lean#L13-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/WhittakerCoeffNeZeroFiniteAdeleMemCompact.lean#L13-L50

import Definitions.hex_fd.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_ThInf
import Definitions.hex_1f.hex_3f.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerUnipotentMulEqAdditiveCharMul
import Definitions.hex_89.hex_15.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsLevelUnipotentInvarianceAutomorphicForm
import Definitions.hex_8a.hex_cf.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsIsCompactAnnihilatorScaledIntegralAdeles
import Definitions.hex_44.hex_e2.Def_Development_AutomorphicArithmetic_WhittakerHecke_EmbedGL2DiagMulUnipotentThetaEq
import Definitions.hex_94.hex_b8.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerCoeffNeZeroFiniteAdeleMemCompact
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent UpperTheory.ConvolutionTheory.RankTwoDescent.TA
open UpperTheory.ConvolutionTheory.R2.G (FS2 nE)
open scoped Classical

theorem UpperTheory.whittakerCoeff_ne_zero_finiteAdele_mem_compact :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (D : Dat ℚ E) (f : Sm E 2), IsAutForm f → Pp.Lf f.1 →
        ∀ C : Set (GL (Fin 2) (A E)), IsCompact C → ∃ K : Set (FiniteAdeleRing (𝓞 ℚ) ℚ), IsCompact K ∧
          ∀ (y : (A ℚ)ˣ), ∀ k ∈ C, Wo D f.1 (em E (aE y) * k) ≠ 0 → (y : A ℚ).2 ∈ K := by sorry

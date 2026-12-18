-- Prove2me | Theorems.hex_76.hex_f9.Thm_UpperTheory_ConvolutionTheory_R2_inf_gen
-- name    : UpperTheory.ConvolutionTheory.R2.inf_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:43:19.508934+00:00
-- url     : https://prove2.me/theorems/76f9f730-605b-5f3d-9d6d-5a74f712a414
-- title:
--   R2: inf gen
-- statement:
--   The R2 construction uses the inf gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/HomCommTrivial.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/HomCommTrivial.lean#L66-L69

import Definitions.hex_97.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_CellGeneric
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational
import Definitions.hex_76.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_HomCommTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.ConvolutionTheory.R2.inf_gen (H : Subgroup (G1 F)) (hn : ∀ b : A F, b.2 = 0 → nU b ∈ H) (hl : ∀ b : A F, b.2 = 0 → nL b ∈ H)
    (g : G1 F) (hg : ∀ i j, (g i j).2 = ((1 : Matrix (Fin 2) (Fin 2) (A F)) i j).2) : g ∈ H := by sorry

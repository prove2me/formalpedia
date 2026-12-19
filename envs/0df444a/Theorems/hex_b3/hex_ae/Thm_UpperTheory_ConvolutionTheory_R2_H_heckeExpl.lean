-- Prove2me | Theorems.hex_b3.hex_ae.Thm_UpperTheory_ConvolutionTheory_R2_H_heckeExpl
-- name    : UpperTheory.ConvolutionTheory.R2.H.heckeExpl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:44:36.689927+00:00
-- url     : https://prove2.me/theorems/b3ae6de7-34da-5cb8-978b-81f50c90f082
-- title:
--   H: hecke Expl
-- statement:
--   The H construction uses the hecke Expl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/HeckeExpl.lean#L165-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnramifiedSplitting/HeckeExpl.lean#L165-L204

import Definitions.hex_08.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_SplitAt
import Definitions.hex_9e.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphDict
import Definitions.hex_b6.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_MemIffLocal
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Definitions.hex_84.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_HeckeExpl
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card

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
open UpperTheory.V.Af.Smo (Eig EigAt)
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H
open scoped Classical
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue

theorem UpperTheory.ConvolutionTheory.R2.H.heckeExpl :
    ∀ (K : Type) [Field K] [NumberField K] (v : P K) (ϖ : (Kv v)ˣ), IsU ϖ → ∃ R : Finset (Kv v), R.card = Ideal.absNorm v.asIdeal ∧ (∀ b ∈ R, IsInt b) ∧
      ∀ (α β : ℂˣ) (W : GL (Fin 2) (Kv v) → ℂ), Eig v {α, β} W → ∀ g,
        q v ^ (1 / 2 : ℂ) * ((α : ℂ) + β) * W g = ∑ b ∈ R, W (g * nL b * dL ϖ 1) + W (g * dL 1 ϖ) ∧ W (g * dL ϖ ϖ) = (α : ℂ) * β * W g := by sorry

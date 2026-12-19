-- Prove2me | Theorems.hex_9c.hex_8c.Thm_UpperTheory_Zero_ConvolutionTheory_EB_sat2Slice
-- name    : UpperTheory.Zero.ConvolutionTheory.EB.sat2Slice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:18:40.507063+00:00
-- url     : https://prove2.me/theorems/9c8c8565-7e54-5c37-a4bd-b43c328e2646
-- title:
--   EB: sat2 Slice
-- statement:
--   The EB construction uses the sat2 Slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/EndomorphismSlices/HeckeComponentVectors/HeckeVecFst.lean#L136-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/EndomorphismSlices/HeckeComponentVectors/HeckeVecFst.lean#L136-L180

import Definitions.hex_67.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_SphComm2
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_8e.hex_73.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_HeckeComponentVectors_HeckeVecFst
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf TypeB TypeH)
open UpperTheory.V.Z.Tf.GlobalTraceComparison
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open UpperTheory.Zero.ConvolutionTheory.EB PositivityTheory.Rg.BcB.F.RS
attribute [local instance] borelG borelF borelA borelH

theorem UpperTheory.Zero.ConvolutionTheory.EB.sat2Slice :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (w : Pl E) (G : H E a b → ℂ) (B₁ B₂ : Multiset ℂˣ), IsSat2 w (pairRt a b w) G B₁ B₂ →
    (∀ (φ : Sm E a) m₂, (φ.1 = fun x => G (x, m₂)) → φ ≠ 0 → IsSatVecGL w (UpperTheory.V.Cj.S.fL a w) φ B₁) ∧
    ∀ (φ : Sm E b) m₁, (φ.1 = fun x => G (m₁, x)) → φ ≠ 0 → IsSatVecGL w (UpperTheory.V.Cj.S.fL b w) φ B₂ := by sorry

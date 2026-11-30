-- Prove2me | Theorems.hex_c1.hex_c5.Thm_Formalism_IndefR_AutomorphicEvaluation_jOf_spec
-- name    : Formalism.IndefR.AutomorphicEvaluation.jOf_spec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:26:54.566165+00:00
-- url     : https://prove2.me/theorems/c1c55785-8332-5c50-b543-00808bf5c1b6
-- title:
--   Automorphic Evaluation: j Of spec
-- statement:
--   The Automorphic Evaluation construction uses the j Of spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SEEofApply.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SEEofApply.lean#L23-L28

import Definitions.hex_e9.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_AutomorphicEvaluation
import Definitions.hex_5c.hex_c3.Def_Formalism_LocalToGlobal_IndefiniteReal_SEEofApply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Formalism.L2.Theta Formalism.IndefR.Mult Formalism.L2.SG.RowDict
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.AutomorphicEvaluation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S : D.what₂.Tau → SPar}

theorem Formalism.IndefR.AutomorphicEvaluation.jOf_spec {M : DSModel (D.sp.Y 0) S} {μ : Measure (GA D (D.sp.Y 0))} {𝓕 : Set (GA D (D.sp.Y 0))}
    {E : Submodule ℂ (MMap M)} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {G : GoodOp X}
    {ι : GA D (D.sp.Y 0) ≃* X.B.I.GA} {c : ℝ} (h : EvalTie M μ 𝓕 E X G ι c) (T : E) :
    (((jOf h T : EEC X G) : L2X X) =ᵐ[muX X] fun x => ev M (vOf h) (T : MMap M) (ι.symm x)) ∧
      ‖((jOf h T : EEC X G) : L2X X)‖ ^ 2 = c * (ipM M μ 𝓕 (T : MMap M) (T : MMap M)).re := by sorry

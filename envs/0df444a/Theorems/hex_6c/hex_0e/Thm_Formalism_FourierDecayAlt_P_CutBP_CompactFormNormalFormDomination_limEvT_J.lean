-- Prove2me | Theorems.hex_6c.hex_0e.Thm_Formalism_FourierDecayAlt_P_CutBP_CompactFormNormalFormDomination_limEvT_J
-- name    : Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination.limEvT_J
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T23:47:31.041794+00:00
-- url     : https://prove2.me/theorems/6c0ef4bb-e37e-598a-be69-9c782faa0e45
-- title:
--   Compact Form Normal Form Domination: lim Ev T J
-- statement:
--   The Compact Form Normal Form Domination construction uses the lim Ev T J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/CompactTopologicalForms/FinalS.lean#L65-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/CompactTopologicalForms/FinalS.lean#L65-L89

import Definitions.hex_da.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CptCopy2
import Definitions.hex_69.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSETopFinal
import Definitions.hex_fe.hex_d5.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_JacobiFieldSquareIntegrable
import Definitions.hex_83.hex_b5.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFTopFormCpt
import Definitions.hex_f8.hex_2e.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_FinalS
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination.limEvT_J (hA : P5.ThmPActualCpt) (h3 : NFTopDomAllJ) (Cb : ℝ) : ∃ Cc : ℝ, ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
    (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (A₀ : ℝ) (p₀ : ℕ) (χ : ℝ → ℝ) (Y : Finset ℝ) (N : ℕ),
    NFHyp Cb Cc p f A₀ p₀ χ N → B.JF p.T.base f ∈ FFKB p →
      LimEvT p χ (TBBx4.fpm p f (fun _ => ContinuousLinearMap.id ℂ Wq) p₀) Y N := by sorry

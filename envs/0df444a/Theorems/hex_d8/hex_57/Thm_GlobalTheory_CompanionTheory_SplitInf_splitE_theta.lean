-- Prove2me | Theorems.hex_d8.hex_57.Thm_GlobalTheory_CompanionTheory_SplitInf_splitE_theta
-- name    : GlobalTheory.CompanionTheory.SplitInf.splitE_theta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:27:24.833184+00:00
-- url     : https://prove2.me/theorems/d85793af-51ec-5c5c-a436-e8d8c0929556
-- title:
--   Split Inf: split E theta
-- statement:
--   The Split Inf construction uses the split E theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCornerGL.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCornerGL.lean#L73-L78

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_d3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCornerGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitInf
variable {G H : Type} [Group G] [Group H]

theorem GlobalTheory.CompanionTheory.SplitInf.splitE_theta (p : G →* H) (s : H →* G) (hps : ∀ y, p (s y) = y) (hc : ∀ y, ∀ k ∈ p.ker, s y * k = k * s y)
    (θ : Monoid.End G) (θ₁ : Monoid.End H) (h : ∀ g, p (θ g) = θ₁ (p g)) (h' : ∀ y, θ (s y) = s (θ₁ y)) (g : G) :
    splitE p s hps hc (θ g) = (θ₁ (splitE p s hps hc g).1, endK p θ θ₁ h (splitE p s hps hc g).2) := by sorry

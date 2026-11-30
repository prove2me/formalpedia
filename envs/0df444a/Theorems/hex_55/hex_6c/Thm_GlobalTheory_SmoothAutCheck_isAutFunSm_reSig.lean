-- Prove2me | Theorems.hex_55.hex_6c.Thm_GlobalTheory_SmoothAutCheck_isAutFunSm_reSig
-- name    : GlobalTheory.SmoothAutCheck.isAutFunSm_reSig
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:02:13.073721+00:00
-- url     : https://prove2.me/theorems/556cb2b7-d5c7-5ec8-814e-181ad095017c
-- title:
--   Smooth Aut Check: is Aut Fun Sm re Sig
-- statement:
--   The Smooth Aut Check construction uses the is Aut Fun Sm re Sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ConjAtFixedIff.lean#L131-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ConjAtFixedIff.lean#L131-L134

import Mathlib
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmoothAutCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)

theorem GlobalTheory.SmoothAutCheck.isAutFunSm_reSig (s : (D.host.E →+* ℂ) → ℕ × ℕ) (φ : GA D V → ℂ) :
    IsAutFunSm θ (reSig V s) φ ↔ IsAutFunSm θ V φ := by sorry

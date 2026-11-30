-- Prove2me | Theorems.hex_67.hex_72.Thm_GlobalTheory_Published_AnalyticOnUJ_contDiff_comp
-- name    : GlobalTheory.Published.AnalyticOnUJ.contDiff_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:24:52.129045+00:00
-- url     : https://prove2.me/theorems/67723ec5-8141-5b54-b1c1-ade3877c60d8
-- title:
--   Analytic On UJ: cont Diff comp
-- statement:
--   The Analytic On UJ construction uses the cont Diff comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HarishChandraModulesOn.lean#L69-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HarishChandraModulesOn.lean#L69-L81

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.Published
open Formalism.BasicNotions.TH (GrpData URep GKMod KFin Smooth ProvA)
open Formalism.MainNotions.SchurIrreducible (IrrU IsHCMod AdmGK IrrGK admQ5)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin UJset)
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.Published.AnalyticOnUJ.contDiff_comp {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {f : Matrix (Fin n) (Fin n) ℂ → E} (hf : AnalyticOnUJ ε f)
    {x : P → Matrix (Fin n) (Fin n) ℂ} (hx : ∀ a b, ContDiff ℝ ∞ fun t => x t a b)
    (hm : ∀ t, x t ∈ UJset ε) : ContDiff ℝ ∞ fun t => f (x t) := by sorry

-- Prove2me | Theorems.hex_56.hex_0b.Thm_GlobalTheory_Grow_finprod_le_mul
-- name    : GlobalTheory.Grow.finprod_le_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:40:28.1023+00:00
-- url     : https://prove2.me/theorems/560b5ee1-1a92-524e-b3bd-41a39e655963
-- title:
--   Grow: finprod le mul
-- statement:
--   The Grow construction uses the finprod le mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsFinNormComparison.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/ExistsFinNormComparison.lean#L74-L78

import Mathlib
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFinNormComparison
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Grow
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open GlobalTheory.AdelicU (absFin absBar finEmb FvBar compFin compInf htFin htInf normFin)
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (infHt finHt finNorm finCoord)

theorem GlobalTheory.Grow.finprod_le_mul {α : Type} {f g K : α → ℝ≥0} (hf : (Function.mulSupport f).Finite)
    (hg : (Function.mulSupport g).Finite) (hK : (Function.mulSupport K).Finite) (h : ∀ a, f a ≤ K a * g a) :
    ∏ᶠ a, f a ≤ (∏ᶠ a, K a) * ∏ᶠ a, g a := by sorry

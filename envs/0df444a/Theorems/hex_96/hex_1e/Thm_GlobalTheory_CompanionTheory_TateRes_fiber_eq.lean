-- Prove2me | Theorems.hex_96.hex_1e.Thm_GlobalTheory_CompanionTheory_TateRes_fiber_eq
-- name    : GlobalTheory.CompanionTheory.TateRes.fiber_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:11.856516+00:00
-- url     : https://prove2.me/theorems/961eecc1-8e26-59f4-8e90-296fef7fdfdf
-- title:
--   Tate Res: fiber eq
-- statement:
--   The Tate Res construction uses the fiber eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L326-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L326-L334

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.Rg.Base1
open scoped ENNReal NNReal NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateRes
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.TateRes.fiber_eq (w : InfinitePlace F) (f : IdeleGroup F → ℝ≥0∞) {t : ℝ} (ht : 0 < t)  :
    ENNReal.ofReal t * ∫⁻ u in normOneFundamentalDomain F,
        th f ((u : IdeleGroup F) * moduleSection w ⟨t, ht⟩) ∂normOneMeasure F =
      ∫⁻ u in normOneFundamentalDomain F, Phi f ((u : IdeleGroup F) * moduleSection w ⟨t, ht⟩) ∂normOneMeasure F := by sorry

-- Prove2me | Theorems.hex_b5.hex_ea.Thm_GlobalTheory_CompanionTheory_TateRes_measurable_fiber
-- name    : GlobalTheory.CompanionTheory.TateRes.measurable_fiber
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:09:00.05843+00:00
-- url     : https://prove2.me/theorems/b5ea3f10-4236-5d0a-b9ef-76dcba881600
-- title:
--   Tate Res: measurable fiber
-- statement:
--   The Tate Res construction uses the measurable fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L185-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L185-L192

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.CompanionTheory.TateRes.measurable_fiber (w : InfinitePlace F) {f : IdeleGroup F → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun y : ℝ => ∫⁻ u in normOneFundamentalDomain F,
      th f ((u : IdeleGroup F) * moduleSection w (expPos y)) ∂normOneMeasure F := by sorry

-- Prove2me | Theorems.hex_64.hex_e1.Thm_GlobalTheory_CompanionTheory_TateRes_md_ray
-- name    : GlobalTheory.CompanionTheory.TateRes.md_ray
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:08:58.897477+00:00
-- url     : https://prove2.me/theorems/64e1f094-63ba-5b6a-b602-04617731a79e
-- title:
--   Tate Res: md ray
-- statement:
--   The Tate Res construction uses the md ray property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L62-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L62-L89

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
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

theorem GlobalTheory.CompanionTheory.TateRes.md_ray (hF : IsTotallyReal F) {θ : ℝ →+* HeckeCharacterZeroLocus.SiegelWeilU.Ainf F} (hθ : Continuous θ) {r : ℝ → IdeleGroup F}
    (hr : IsRay θ r) {δ : ℝ} (hδ : 0 < δ) : md (r δ) = δ ^ Module.finrank ℚ F := by sorry

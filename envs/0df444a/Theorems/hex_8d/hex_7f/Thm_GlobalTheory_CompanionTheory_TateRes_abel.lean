-- Prove2me | Theorems.hex_8d.hex_7f.Thm_GlobalTheory_CompanionTheory_TateRes_abel
-- name    : GlobalTheory.CompanionTheory.TateRes.abel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:10:11.092481+00:00
-- url     : https://prove2.me/theorems/8d7fba75-261c-5b66-a67d-db9ae5bfa39a
-- title:
--   Tate Res: abel
-- statement:
--   The Tate Res construction uses the abel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L108-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralFormula.lean#L108-L183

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

theorem GlobalTheory.CompanionTheory.TateRes.abel {J : ℝ → ℝ≥0∞} (hJ : Measurable J) {B L : ℝ≥0∞} (hB : B ≠ ⊤) (hle : ∀ y, J y ≤ B) {y₀ : ℝ}
    (h0 : ∀ y, y₀ < y → J y = 0) (hL : Tendsto J atBot (𝓝 L)) :
    (∀ s : ℝ, 1 < s → ∫⁻ y, ENNReal.ofReal (Real.exp ((s - 1) * y)) * J y ≠ ⊤) ∧
    Tendsto (fun s : ℝ => ENNReal.ofReal (s - 1) * ∫⁻ y, ENNReal.ofReal (Real.exp ((s - 1) * y)) * J y)
      (𝓝[>] 1) (𝓝 L) := by sorry

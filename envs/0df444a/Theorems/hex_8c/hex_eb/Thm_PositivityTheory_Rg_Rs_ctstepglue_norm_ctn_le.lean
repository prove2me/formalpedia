-- Prove2me | Theorems.hex_8c.hex_eb.Thm_PositivityTheory_Rg_Rs_ctstepglue_norm_ctn_le
-- name    : PositivityTheory.Rg.Rs.ctstepglue.norm_ctn_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:35:21.055236+00:00
-- url     : https://prove2.me/theorems/8ceb9928-cb88-5328-b35d-581deb566a26
-- title:
--   ctstepglue: norm ctn le
-- statement:
--   The ctstepglue construction uses the norm ctn le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConstantTermSteps/UnipGLMemAdelicBorel.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConstantTermSteps/UnipGLMemAdelicBorel.lean#L42-L56

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_45.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConstantTermSteps_ConjBlock
import Definitions.hex_e5.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConstantTermSteps_UnipGLMemAdelicBorel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology Polynomial
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.ctstepglue
open PositivityTheory.Rg.Rs.An
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.Rg.Rs.ctstepglue.norm_ctn_le {r : ℕ} (φ : AdelicGLn.AdelicGL K n → ℂ) {D : Set (UPos n r → 𝔸[K])}
    (hD : IsCompact D) (hFD : unipFundamentalDomain K n r ⊆ D) (g : AdelicGLn.AdelicGL K n)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ X ∈ D, ‖φ (unipGL X * g)‖ ≤ M) : ‖ctn r φ g‖ ≤ M := by sorry

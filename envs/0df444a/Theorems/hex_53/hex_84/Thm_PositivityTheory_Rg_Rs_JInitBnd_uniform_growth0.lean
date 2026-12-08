-- Prove2me | Theorems.hex_53.hex_84.Thm_PositivityTheory_Rg_Rs_JInitBnd_uniform_growth0
-- name    : PositivityTheory.Rg.Rs.JInitBnd.uniform_growth0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:02:00.452524+00:00
-- url     : https://prove2.me/theorems/53849a1d-316e-5d4b-bbb7-24e8f642418b
-- title:
--   JInit Bnd: uniform growth0
-- statement:
--   The JInit Bnd construction uses the uniform growth0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UniformInitialGrowth/InitBnd.lean#L151-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UniformInitialGrowth/InitBnd.lean#L151-L188

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_b2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermModerateGrowth
import Definitions.hex_2e.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UniformInitialGrowth_InitBnd
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JInitBnd
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsTotallyComplex E]

theorem PositivityTheory.Rg.Rs.JInitBnd.uniform_growth0 (φ : Sm E n) (hopen : IsOpen {k | finRep E n k φ = φ}) (N0 : ℕ)
    (hgr : ∀ g, ∃ C : ℝ, ∀ y, ‖φ.1 (g * infGL E n y)‖ ≤ C * GlobalTheory.CuspRep.height y ^ N0)
    {Ω : Set (GA E n)} (hΩ : IsCompact Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ω, ∀ y, ‖φ.1 (h * infGL E n y)‖ ≤ C * GlobalTheory.CuspRep.height y ^ N0 := by sorry

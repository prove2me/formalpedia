-- Prove2me | Theorems.hex_75.hex_3a.Thm_PositivityTheory_Rg_Rs_JInitBnd_height_dg
-- name    : PositivityTheory.Rg.Rs.JInitBnd.height_dg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T04:03:45.605846+00:00
-- url     : https://prove2.me/theorems/753a993e-7ddf-5903-8d5f-c2002406de11
-- title:
--   JInit Bnd: height dg
-- statement:
--   The JInit Bnd construction uses the height dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UniformInitialGrowth/InitBnd.lean#L109-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UniformInitialGrowth/InitBnd.lean#L109-L135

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
omit [IsTotallyComplex E]

theorem PositivityTheory.Rg.Rs.JInitBnd.height_dg (x : Fin n → ℝ) (R : ℝ) (hR : ∀ i, |x i| ≤ R) (hR0 : 0 ≤ R) :
    GlobalTheory.CuspRep.height (dg (E := E) x) ≤ 3 * Real.exp R := by sorry

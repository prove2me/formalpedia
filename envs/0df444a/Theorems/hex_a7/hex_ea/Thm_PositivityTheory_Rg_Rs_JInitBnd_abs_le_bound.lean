-- Prove2me | Theorems.hex_a7.hex_ea.Thm_PositivityTheory_Rg_Rs_JInitBnd_abs_le_bound
-- name    : PositivityTheory.Rg.Rs.JInitBnd.abs_le_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T04:03:15.753788+00:00
-- url     : https://prove2.me/theorems/a7eaea27-1ab7-5192-81c3-f4b6c10206a8
-- title:
--   JInit Bnd: abs le bound
-- statement:
--   The JInit Bnd construction uses the abs le bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UniformInitialGrowth/InitBnd.lean#L35-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UniformInitialGrowth/InitBnd.lean#L35-L58

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_b2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermModerateGrowth
import Definitions.hex_2e.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UniformInitialGrowth_InitBnd
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem PositivityTheory.Rg.Rs.JInitBnd.abs_le_bound (x : Fin n → ℝ) (t₀ : ℝ) (hx : ∀ r, -t₀ ≤ An.sr x r)
    (hlast : ∀ i : Fin n, (i : ℕ) + 1 = n → x i = 0) (i : Fin n) :
    |x i| ≤ ∑ r ∈ Finset.range n, An.sr x r + 2 * (n : ℝ) * t₀ := by sorry

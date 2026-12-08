-- Prove2me | Theorems.hex_cc.hex_08.Thm_PositivityTheory_Rg_Rs_JInitBnd_sr_eq
-- name    : PositivityTheory.Rg.Rs.JInitBnd.sr_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T04:03:15.091689+00:00
-- url     : https://prove2.me/theorems/cc086729-e979-57ed-badc-bf07a369ff68
-- title:
--   JInit Bnd: sr eq
-- statement:
--   The JInit Bnd construction uses the sr eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UniformInitialGrowth/InitBnd.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/UniformInitialGrowth/InitBnd.lean#L16-L17

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_b2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermModerateGrowth
import Definitions.hex_2e.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UniformInitialGrowth_InitBnd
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

theorem PositivityTheory.Rg.Rs.JInitBnd.sr_eq (x : Fin n → ℝ) {r : ℕ} (h0 : 0 < r) (h1 : r < n) : An.sr x r = ext0 x (r - 1) - ext0 x r := by sorry

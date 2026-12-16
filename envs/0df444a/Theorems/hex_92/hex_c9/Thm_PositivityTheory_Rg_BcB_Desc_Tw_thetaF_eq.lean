-- Prove2me | Theorems.hex_92.hex_c9.Thm_PositivityTheory_Rg_BcB_Desc_Tw_thetaF_eq
-- name    : PositivityTheory.Rg.BcB.Desc.Tw.thetaF_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:39:21.99918+00:00
-- url     : https://prove2.me/theorems/92c90302-705c-50c8-9a96-461f3d490d91
-- title:
--   Tw: theta F eq
-- statement:
--   The Tw construction uses the theta F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/GlobalHarmonicExistence/InvolutionIntegrals/IntegralCompInvol.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/GlobalHarmonicExistence/InvolutionIntegrals/IntegralCompInvol.lean#L33-L36

import Mathlib
import Definitions.hex_dd.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsThetaInvolution
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_83.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_GlobalHarmonicExistence_InvolutionIntegrals_IntegralCompInvol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc GlobalTheory.CompanionTheory.TwY
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.Desc.Tw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem PositivityTheory.Rg.BcB.Desc.Tw.thetaF_eq (g : GL (Fin n) (Af E)) : thetaF E n g = tF E n g := by sorry

-- Prove2me | Theorems.hex_bc.hex_0b.Thm_PositivityTheory_Rg_BcB_CG_PMul_ent_conv
-- name    : PositivityTheory.Rg.BcB.CG.PMul.ent_conv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:47:21.387009+00:00
-- url     : https://prove2.me/theorems/bc0b6979-74aa-55b4-a0ca-2d63b5432eea
-- title:
--   PMul: ent conv
-- statement:
--   The PMul construction uses the ent conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/EntryLeOfLg.lean#L113-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/EntryLeOfLg.lean#L113-L137

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_f7.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntryLeOfLg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open scoped Classical
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.PMul
variable {n : ℕ}

theorem PositivityTheory.Rg.BcB.CG.PMul.ent_conv [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (M : KMod n)
    {k k' : Mat n → (M.V →L[ℂ] M.V)} (hk : Continuous fun y : G n => k y.val)
    (hks : HasCompactSupport fun y : G n => k y.val) (hk' : Continuous fun y : G n => k' y.val) (x : G n)
    (i j : Ix M) :
    ent M (PositivityTheory.RgBcC.conv μ M k k' x.val) i j =
      ∑ m, ∫ y, ent M (k y.val) i m * ent M (k' (y⁻¹ * x).val) m j ∂μ := by sorry

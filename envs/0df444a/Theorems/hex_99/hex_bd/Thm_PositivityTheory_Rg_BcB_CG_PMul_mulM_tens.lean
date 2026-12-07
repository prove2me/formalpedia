-- Prove2me | Theorems.hex_99.hex_bd.Thm_PositivityTheory_Rg_BcB_CG_PMul_mulM_tens
-- name    : PositivityTheory.Rg.BcB.CG.PMul.mulM_tens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:45:06.94687+00:00
-- url     : https://prove2.me/theorems/99bde354-21ee-5002-899e-30ed53e1e9f6
-- title:
--   PMul: mul M tens
-- statement:
--   The PMul construction uses the mul M tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/EntryLeOfLg.lean#L185-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/EntryLeOfLg.lean#L185-L215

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b n : ℕ}

theorem PositivityTheory.Rg.BcB.CG.PMul.mulM_tens (D : Dom E a b) [MeasurableSpace (G a)] [BorelSpace (G a)] [MeasurableSpace (G b)] [BorelSpace (G b)]
    [MeasurableSpace (Hf E a b)] [BorelSpace (Hf E a b)] (μa : Measure (G a)) [μa.IsHaarMeasure]
    (μb : Measure (G b)) [μb.IsHaarMeasure] (ν : Measure (Hf E a b)) [ν.IsHaarMeasure]
    {Ma : Mods E a} {Mb : Mods E b} {κ : Type} [Fintype κ]
    {ka ka' : Kers Ma} {kb kb' : Kers Mb} {va va' vb vb'} {T T' : ℝ} {ψ ψ' : Matrix κ κ (Hf E a b → ℂ)}
    (hC : Compat D μa μb ν) (hka : IsMults μa ka va T) (hkb : IsMults μb kb vb T) (hka' : IsMults μa ka' va' T')
    (hkb' : IsMults μb kb' vb' T') (hψ : IsFinM ψ) (hψ' : IsFinM ψ') :
    mulM D.μ (tens ka kb ψ) (tens ka' kb' ψ') = tens (convK μa ka ka') (convK μb kb kb') (mulF ν ψ ψ') := by sorry

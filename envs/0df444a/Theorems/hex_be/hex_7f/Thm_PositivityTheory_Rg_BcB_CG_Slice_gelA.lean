-- Prove2me | Theorems.hex_be.hex_7f.Thm_PositivityTheory_Rg_BcB_CG_Slice_gelA
-- name    : PositivityTheory.Rg.BcB.CG.Slice.gelA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:01:00.239723+00:00
-- url     : https://prove2.me/theorems/be7f0778-21b5-525a-a71e-24670bdc0b17
-- title:
--   Slice: gel A
-- statement:
--   The Slice construction uses the gel A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/ContinuousOnFtA.lean#L262-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/ContinuousOnFtA.lean#L262-L305

import Definitions.hex_6b.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSlice
import Definitions.hex_35.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_KernelDerivativeFarZero
import Definitions.hex_bf.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousOnFtA
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open scoped Classical InnerProductSpace
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.Slice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {Ma : Mods E a} {Mb : Mods E b} {κ : Type} [Fintype κ]
variable [MeasurableSpace (G a)] [BorelSpace (G a)] [MeasurableSpace (G b)] [BorelSpace (G b)]
  [MeasurableSpace (Hf E a b)] [BorelSpace (Hf E a b)] {μa : Measure (G a)} [μa.IsHaarMeasure]
  {μb : Measure (G b)} [μb.IsHaarMeasure] {ν : Measure (Hf E a b)} [ν.IsHaarMeasure]

theorem PositivityTheory.Rg.BcB.CG.Slice.gelA (hW : WaveEx) (hF : CompatFub) (hTT : TensTest) (D : Dom E a b) (hC : Compat D μa μb ν)
    (v : InfinitePlace E) {ka : Kers Ma} {kb : Kers Mb} {va : InfinitePlace E → Inf a → ℂ}
    {vb : InfinitePlace E → Inf b → ℂ} {T : ℝ} {ψ : Matrix κ κ (Hf E a b → ℂ)} {f : Io Ma Mb κ → H E a b → ℂ}
    {g : ℝ → ℝ} {s : Bool} {m : ℕ} (hka : IsMults μa ka va T) (hkb : IsMults μb kb vb T) (hψ : IsFinM ψ)
    (hg : IsBump g T) (hf : ∀ i, Continuous (f i)) {c c' : ℂ} (hc : c ≠ 0)
    (hrep : conv D.μ (tens ka kb ψ) f = c • f) (k' : Mat a → ((Ma v).V →L[ℂ] (Ma v).V))
    (hk0 : IsKer μa (Ma v) [] g (ka v)) (hk' : IsKer μa (Ma v) [(s, m)] g k')
    (hrep' : conv D.μ (tens (Function.update ka v k') kb ψ) f = c' • f) (i : Io Ma Mb κ) (y : GA E a) (m₂ : GA E b)
    {x : Mat a} (hx : x ∈ GLs a) :
    gel s m (PositivityTheory.RgBcC.Bridge.along v y fun z => f i (z, m₂)) x =
      (c' / c) • PositivityTheory.RgBcC.Bridge.along v y (fun z => f i (z, m₂)) x := by sorry

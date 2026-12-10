-- Prove2me | Theorems.hex_85.hex_7e.Thm_PositivityTheory_RgUd_T_Nil_Four_Phi2_fourier_transform_vanishes_on_fibre
-- name    : PositivityTheory.RgUd.T.Nil.Four.Phi2.fourier_transform_vanishes_on_fibre
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:19:56.042892+00:00
-- url     : https://prove2.me/theorems/857e9aed-a91f-5120-ab02-9d7f80a1768f
-- title:
--   Phi2: fourier transform vanishes on fibre
-- statement:
--   The Phi2 construction uses the fourier transform vanishes on fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/FourierTransforms/FourierTransformPreservesCompact.lean#L25-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/FourierTransforms/FourierTransformPreservesCompact.lean#L25-L45

import Definitions.hex_f4.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_CharacteristicFunctionIntegralApply
import Definitions.hex_3a.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_FourierTransformPreservesCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four PositivityTheory.RgUd.T.Nil.Four.Phi2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
variable [MeasurableSpace k] [BorelSpace k] (ψ : AddChar k Circle) (ν : Measure k) [ν.IsAddHaarMeasure]
  (hZ : CR Z) (h : Hyp Z)
include hZ h

theorem PositivityTheory.RgUd.T.Nil.Four.Phi2.fourier_transform_vanishes_on_fibre (f : Sp k n → ℂ) {y : Fin (Module.finrank k Z) → k} (hf0 : ∀ q ∈ Fib Z y, f q = 0) {p : Sp k n}
    (hp : p ∈ Fib Z y) : phi0 ψ ν hZ h f p = 0 := by sorry

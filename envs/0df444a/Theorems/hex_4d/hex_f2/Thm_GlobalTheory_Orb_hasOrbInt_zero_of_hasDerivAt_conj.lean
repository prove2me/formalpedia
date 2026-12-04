-- Prove2me | Theorems.hex_4d.hex_f2.Thm_GlobalTheory_Orb_hasOrbInt_zero_of_hasDerivAt_conj
-- name    : GlobalTheory.Orb.hasOrbInt_zero_of_hasDerivAt_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:46:13.0224+00:00
-- url     : https://prove2.me/theorems/4df29e08-01b8-5a96-9235-cab444a2ad22
-- title:
--   Orb: has Orb Int zero of has Deriv At conj
-- statement:
--   The Orb construction uses the has Orb Int zero of has Deriv At conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralZeroOfDerivativeAlongConjCurve.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralZeroOfDerivativeAlongConjCurve.lean#L94-L96

import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_76.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralZeroOfDerivativeAlongConjCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.Orb
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open scoped ContDiff
open GlobalTheory.AutomorphicL2Unitary Set
open GlobalTheory GlobalTheory.Orb

theorem GlobalTheory.Orb.hasOrbInt_zero_of_hasDerivAt_conj : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (s : H), IsProperOrbit (cent s) s → ∀ (dt : Measure (cent s)) [dt.IsHaarMeasure] [dt.IsMulRightInvariant] (c : ℝ → H), Continuous c → ∀ (f f' : H → ℂ), Continuous f → HasCompactSupport f → Continuous f' → HasCompactSupport f' → (∀ (g : H) (u : ℝ), HasDerivAt (fun v : ℝ => f ((c v)⁻¹ * g * c v)) (f' ((c u)⁻¹ * g * c u)) u) → HasOrbInt μ s dt f' 0 := by sorry

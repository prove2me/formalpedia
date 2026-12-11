-- Prove2me | Theorems.hex_9d.hex_37.Thm_PositivityTheory_RgUd_TP_Nil_Four_test_vector_mem_schwartz_bruhat
-- name    : PositivityTheory.RgUd.TP.Nil.Four.test_vector_mem_schwartz_bruhat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T21:44:33.664969+00:00
-- url     : https://prove2.me/theorems/9d3751da-cca8-580c-a6c5-6428875324ca
-- title:
--   Four: test vector mem schwartz bruhat
-- statement:
--   The Four construction uses the test vector mem schwartz bruhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/FourierTransformTranslationInvariant.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/FourierTransformTranslationInvariant.lean#L44-L49

import Definitions.hex_86.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_PartialFourierFirstCoordinates
import Definitions.hex_68.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_FourierTransformTranslationInvariant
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
set_option linter.unusedSectionVars false
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Four
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
variable {τ : Matrix (Fin n) (Fin n) k →ₗ[k] k} {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
  [MeasurableSpace k] [BorelSpace k] (ψ : AddChar k Circle) (ν : Measure k) [ν.IsAddHaarMeasure]
  (h : Hyp τ Z)
include h

theorem PositivityTheory.RgUd.TP.Nil.Four.test_vector_mem_schwartz_bruhat {c : kˣ} (hc : HasConductor ψ c) {f : Sp k n → ℂ} (hf : f ∈ supportedIn (Set.univ : Set (Sp k n))) :
    phi0 ψ ν h f ∈ supportedIn (Set.univ : Set (Sp k n)) := by sorry

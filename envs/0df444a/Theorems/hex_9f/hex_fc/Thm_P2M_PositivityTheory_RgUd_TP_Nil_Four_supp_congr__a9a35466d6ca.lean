-- Prove2me | Theorems.hex_9f.hex_fc.Thm_P2M_PositivityTheory_RgUd_TP_Nil_Four_supp_congr__a9a35466d6ca
-- name    : P2M_PositivityTheory_RgUd_TP_Nil_Four_supp_congr__a9a35466d6ca
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:47:56.515309+00:00
-- url     : https://prove2.me/theorems/9ffc30fd-7f66-5766-98e1-d29a9ca18073
-- title:
--   P2 M Positivity Theory Rg Ud TP Nil Four supp congr  a9a35466d6ca: P2 M Positivity Theory Rg Ud TP Nil Four supp congr  a9a35466d6ca
-- statement:
--   The P2 M Positivity Theory Rg Ud TP Nil Four supp congr  a9a35466d6ca construction uses the P2 M Positivity Theory Rg Ud TP Nil Four supp congr  a9a35466d6ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/SuppCongr.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/TwistedPieces/IntegralParts/HaarFourierSupport/SuppCongr.lean#L15-L19

import Definitions.hex_68.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_FourierTransformTranslationInvariant
import Definitions.hex_60.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_SuppCongr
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

theorem P2M_PositivityTheory_RgUd_TP_Nil_Four_supp_congr__a9a35466d6ca {C : Set (Sp k n)} {ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ} (h : Supp ξ C) {f g : Sp k n → ℂ}
    (hf : f ∈ supportedIn (Set.univ : Set (Sp k n))) (hg : g ∈ supportedIn (Set.univ : Set (Sp k n)))
    (e : ∀ p ∈ C, f p = g p) : ξ f = ξ g := by sorry

alias «PositivityTheory».«RgUd».«TP».«Nil».«Four».«supp_congr'» := P2M_PositivityTheory_RgUd_TP_Nil_Four_supp_congr__a9a35466d6ca

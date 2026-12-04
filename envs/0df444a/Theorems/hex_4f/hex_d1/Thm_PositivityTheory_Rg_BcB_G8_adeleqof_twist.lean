-- Prove2me | Theorems.hex_4f.hex_d1.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_twist
-- name    : PositivityTheory.Rg.BcB.G8.adeleqof_twist
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:34:29.723909+00:00
-- url     : https://prove2.me/theorems/4fd1a31d-f70e-50e8-a5fa-3cc0e2e50251
-- title:
--   G8: adeleqof twist
-- statement:
--   The G8 construction uses the adeleqof twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/LocalComparisonSplitting/PAdelEqOf.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/LocalComparisonSplitting/PAdelEqOf.lean#L73-L76

import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_7a.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PAdelEqOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem PositivityTheory.Rg.BcB.G8.adeleqof_twist (hT : TranslAd) {u : GL (Fin n) E} (hu : IsTransl u) (d : GL (Fin n) E) (g : GA E n) :
    twConj (thetaA E n) g (ratGL E n d) * (ratGL E n u)⁻¹ = g⁻¹ * ratGL E n (d * u⁻¹) * thetaGL n (conjAd E) g := by sorry

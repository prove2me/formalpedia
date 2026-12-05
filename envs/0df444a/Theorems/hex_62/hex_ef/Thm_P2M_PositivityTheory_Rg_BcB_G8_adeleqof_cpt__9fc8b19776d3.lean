-- Prove2me | Theorems.hex_62.hex_ef.Thm_P2M_PositivityTheory_Rg_BcB_G8_adeleqof_cpt__9fc8b19776d3
-- name    : P2M_PositivityTheory_Rg_BcB_G8_adeleqof_cpt__9fc8b19776d3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:37:24.910857+00:00
-- url     : https://prove2.me/theorems/62efbb89-1889-5916-ab08-ec92cf9e8e01
-- title:
--   P2 M Positivity Theory Rg Bc B G8 adeleqof cpt  9fc8b19776d3: P2 M Positivity Theory Rg Bc B G8 adeleqof cpt  9fc8b19776d3
-- statement:
--   The P2 M Positivity Theory Rg Bc B G8 adeleqof cpt  9fc8b19776d3 construction uses the P2 M Positivity Theory Rg Bc B G8 adeleqof cpt  9fc8b19776d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/LocalComparisonSplitting/PAdelEqOf.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/LocalComparisonSplitting/PAdelEqOf.lean#L84-L88

import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_7a.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PAdelEqOf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem P2M_PositivityTheory_Rg_BcB_G8_adeleqof_cpt__9fc8b19776d3 (hT : TranslAd) {u : GL (Fin n) E} (hu : IsTransl u) (d : GL (Fin n) E) (g : GA E n) (w : Pl E) :
    cpt' w u (twConj (thetaA E n) g (ratGL E n d)) = GeneralLinearGroup.map (pLoc E w) (thF E n
      ((GeneralLinearGroup.map (pFin E) g)⁻¹ * ratF E n (d * u⁻¹) * thF E n (GeneralLinearGroup.map (pFin E) g))) := by sorry

alias «PositivityTheory».«Rg».«BcB».«G8».«adeleqof_cpt'» := P2M_PositivityTheory_Rg_BcB_G8_adeleqof_cpt__9fc8b19776d3

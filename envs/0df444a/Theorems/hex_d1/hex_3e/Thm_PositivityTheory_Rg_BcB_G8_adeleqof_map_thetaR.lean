-- Prove2me | Theorems.hex_d1.hex_3e.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_map_thetaR
-- name    : PositivityTheory.Rg.BcB.G8.adeleqof_map_thetaR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:33:28.722627+00:00
-- url     : https://prove2.me/theorems/d13e19b6-0610-5464-a617-d13942db8ffb
-- title:
--   G8: adeleqof map theta R
-- statement:
--   The G8 construction uses the adeleqof map theta R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/LocalComparisonSplitting/PAdelEqOf.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ThetaNormCommutation/LocalComparisonSplitting/PAdelEqOf.lean#L26-L33

import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_7a.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PAdelEqOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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

theorem PositivityTheory.Rg.BcB.G8.adeleqof_map_thetaR {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (σ : R →+* R) (τ : S →+* S)
    (hf : ∀ y, f (σ y) = τ (f y)) (m : ℕ) (g : GL (Fin m) R) :
    GeneralLinearGroup.map f (thetaR σ m g) = thetaR τ m (GeneralLinearGroup.map f g) := by sorry

-- Prove2me | Theorems.hex_ab.hex_ea.Thm_CrystallineSemistableComparison_pull_pull
-- name    : CrystallineSemistableComparison.pull_pull
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:01:34.665057+00:00
-- url     : https://prove2.me/theorems/abeab1d7-adb6-5ffa-a232-1a593744416e
-- title:
--   Crystalline Semistable Comparison: pull pull
-- statement:
--   The Crystalline Semistable Comparison construction uses the pull pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/CrSEqOne.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/CrSEqOne.lean#L56-L61

import Mathlib
import Definitions.hex_83.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubThickRees
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Theorems.hex_be.hex_51.Thm_GlobalTheory_DeRham_GrpMor_pull_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison
universe u v w

theorem CrystallineSemistableComparison.pull_pull {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {σ : R →+* R'} {σ' : R' →+* R''} (σ'' : R →+* R'')
    [RingHomCompTriple σ σ' σ''] {C C' C'' : Type 1} [Category.{0} C] [Category.{0} C'] [Category.{0} C''] {F : C ⥤ ModuleCat.{0} R}
    {F' : C' ⥤ ModuleCat.{0} R'} {F'' : C'' ⥤ ModuleCat.{0} R''} (m : CH.Mor F F' σ) (m' : CH.Mor F' F'' σ') (n : ℕ) (x : CH.H F n) :
    m'.pull n (m.pull n x) = (m.comp (σ'' := σ'') m').pull n x := by sorry

-- Prove2me | Theorems.hex_81.hex_01.Thm_PositivityTheory_LocInh_reg_core
-- name    : PositivityTheory.LocInh.reg_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:28:21.709288+00:00
-- url     : https://prove2.me/theorems/810136e9-5dab-5862-a377-25f552d813df
-- title:
--   Loc Inh: reg core
-- statement:
--   The Loc Inh construction uses the reg core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AwayExistsSelf.lean#L146-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AwayExistsSelf.lean#L146-L155

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b7.hex_66.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AwayExistsSelf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
variable {ε : PreTilt (normInteger ℂ_[l]) l} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[l]) l) l).symm ε) ≠ 1)
include hζ
set_option maxHeartbeats 1600000

theorem PositivityTheory.LocInh.reg_core (K : FinExt l) {u : Per6.Bcris l} (hu : IsUnit u)
    (eu : algebraMap (Per6.BdRp l) (Per6.BdR l) (ACris.iota ℂ_[l] l (ACris.periodT hε)) = ιCD l u)
    {b : Per6.Bcris l} (hb0 : b ≠ 0) (hb : ∀ g ∈ GK K, ∃ q : ℚ_[l], Per6.σB g b = qB l q * b)
    {n : ℕ} {y : ACris.BCrisPlus ℂ_[l] l}
    (h : invPlusD l y = cD l (ACris.periodT hε) ^ n * ιCD l b) : IsUnit b := by sorry

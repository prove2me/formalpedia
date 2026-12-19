-- Prove2me | Theorems.hex_99.hex_4f.Thm_P2M_PositivityTheory_LocInh_reg_exists__CD_280cf3ff82e4
-- name    : P2M_PositivityTheory_LocInh_reg_exists__CD_280cf3ff82e4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:29:19.259076+00:00
-- url     : https://prove2.me/theorems/994fa22f-615b-559e-adc1-4d43b85cf049
-- title:
--   P2 M Positivity Theory Loc Inh reg exists  CD 280cf3ff82e4: P2 M Positivity Theory Loc Inh reg exists  CD 280cf3ff82e4
-- statement:
--   The P2 M Positivity Theory Loc Inh reg exists  CD 280cf3ff82e4 construction uses the P2 M Positivity Theory Loc Inh reg exists  CD 280cf3ff82e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AwayExistsSelf.lean#L121-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AwayExistsSelf.lean#L121-L127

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
set_option maxHeartbeats 1600000

theorem P2M_PositivityTheory_LocInh_reg_exists__CD_280cf3ff82e4 {u : Per6.Bcris l} (hu : IsUnit u)
    (e : algebraMap (Per6.BdRp l) (Per6.BdR l) (ACris.iota ℂ_[l] l (ACris.periodT hε)) = ιCD l u)
    (c : ACris.BCris hε) : ∃ b, ιCD l b = ACris.iotaB hε hζ c := by sorry

alias «PositivityTheory».«LocInh».«reg_exists_ιCD» := P2M_PositivityTheory_LocInh_reg_exists__CD_280cf3ff82e4

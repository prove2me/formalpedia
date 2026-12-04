-- Prove2me | Theorems.hex_4b.hex_34.Thm_CrystallineSemistableComparison_SH_red_pull
-- name    : CrystallineSemistableComparison.SH.red_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:23:03.969639+00:00
-- url     : https://prove2.me/theorems/4b34b392-0db2-5d25-b35e-d29bd6a24877
-- title:
--   SH: red pull
-- statement:
--   The SH construction uses the red pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/RedGalBase.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/RedGalBase.lean#L81-L86

import Mathlib
import Definitions.hex_80.hex_8c.Def_P2M_SchFnPtTw_f300f6c82fe8
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_ac.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_RedGalBase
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
open GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison
open CrystallineSemistableComparison.SH
open B PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)
variable {F} {F' : Fn O}

theorem CrystallineSemistableComparison.SH.red_pull (u : Fn.Map F F') (k : Bool) (n j : ℕ) (x : Hc F' κ k (n + 1) j) :
    redHc F κ k n.le_succ j (pullHc κ u k (n + 1) j x) = pullHc κ u k n j (redHc F' κ k n.le_succ j x) := by sorry

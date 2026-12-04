-- Prove2me | Theorems.hex_4f.hex_81.Thm_CrystallineSemistableComparison_SH_phi_base
-- name    : CrystallineSemistableComparison.SH.phi_base
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:28:58.967623+00:00
-- url     : https://prove2.me/theorems/4f811842-1ee2-5e77-a57a-b51e1bcd8a5d
-- title:
--   SH: phi base
-- statement:
--   The SH construction uses the phi base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/RedGalBase.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/RedGalBase.lean#L41-L44

import Mathlib
import Definitions.hex_80.hex_8c.Def_P2M_SchFnPtTw_f300f6c82fe8
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_ac.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_RedGalBase
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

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

theorem CrystallineSemistableComparison.SH.phi_base (n : ℕ) (B₀ : CommRingCat.{0}) (y : (F.ptK (κb κ true n)).obj B₀) :
    ((phiPt F κ (n + 1)).app B₀ ((basePt F _ (red_κb κ true n.le_succ)).app B₀ y)).1.2 =
      ((basePt F _ (red_κb κ true n.le_succ)).app B₀ ((phiPt F κ n).app B₀ y)).1.2 := by sorry

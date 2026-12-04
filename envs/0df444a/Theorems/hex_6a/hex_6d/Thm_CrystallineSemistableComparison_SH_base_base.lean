-- Prove2me | Theorems.hex_6a.hex_6d.Thm_CrystallineSemistableComparison_SH_base_base
-- name    : CrystallineSemistableComparison.SH.base_base
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:52:59.520481+00:00
-- url     : https://prove2.me/theorems/6a6d422e-59ac-5e85-885b-e3292a26018a
-- title:
--   SH: base base
-- statement:
--   The SH construction uses the base base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/RedGalBase.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/RedGalBase.lean#L24-L26

import Mathlib
import Definitions.hex_80.hex_8c.Def_P2M_SchFnPtTw_f300f6c82fe8
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_ac.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_RedGalBase
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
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
open GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison
open CrystallineSemistableComparison.SH
open B PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)
variable {k₁ k₂ k₃ k₄ : Type} [CommRing k₁] [CommRing k₂] [CommRing k₃] [CommRing k₄] {κ₁ : O →+* k₁} {κ₂ : O →+* k₂} {κ₃ : O →+* k₃}
  {κ₄ : O →+* k₄}

theorem CrystallineSemistableComparison.SH.base_base {τa : k₁ →+* k₂} {τb : k₂ →+* k₄} {τc : k₁ →+* k₃} {τd : k₃ →+* k₄} (ha : τa.comp κ₁ = κ₂) (hb : τb.comp κ₂ = κ₄)
    (hc : τc.comp κ₁ = κ₃) (hd : τd.comp κ₃ = κ₄) (B₀ : CommRingCat.{0}) (y : (F.ptK κ₄).obj B₀) :
    ((basePt F τa ha).app B₀ ((basePt F τb hb).app B₀ y)).1.2 = ((basePt F τc hc).app B₀ ((basePt F τd hd).app B₀ y)).1.2 := by sorry

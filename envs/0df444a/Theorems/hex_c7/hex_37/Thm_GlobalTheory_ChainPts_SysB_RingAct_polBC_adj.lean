-- Prove2me | Theorems.hex_c7.hex_37.Thm_GlobalTheory_ChainPts_SysB_RingAct_polBC_adj
-- name    : GlobalTheory.ChainPts.SysB.RingAct.polBC_adj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:51:01.493677+00:00
-- url     : https://prove2.me/theorems/c73721f9-e0ed-594e-b441-21dabb058182
-- title:
--   Ring Act: pol BC adj
-- statement:
--   The Ring Act construction uses the pol BC adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BarSmulDualVec.lean#L83-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BarSmulDualVec.lean#L83-L93

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_27.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BarSmulDualVec
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec EF_dualVec)
open GlobalTheory.RingChain
open GlobalTheory.PDivGroup GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingAct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {G H : PDivGroup p O}
variable (O' : Type) [CommRing O'] [Algebra O O']

theorem GlobalTheory.ChainPts.SysB.RingAct.polBC_adj (pol : G ≅ G.dual) (f g : G ⟶ G) (h : g ≫ pol.hom = pol.hom ≫ dualHom G G f) :
    PDivGroup.baseChangeMap O' g ≫ polBC pol O' = polBC pol O' ≫ dualHom _ _ (PDivGroup.baseChangeMap O' f) := by sorry

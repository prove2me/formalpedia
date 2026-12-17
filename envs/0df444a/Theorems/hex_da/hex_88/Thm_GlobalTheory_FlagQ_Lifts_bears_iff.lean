-- Prove2me | Theorems.hex_da.hex_88.Thm_GlobalTheory_FlagQ_Lifts_bears_iff
-- name    : GlobalTheory.FlagQ.Lifts.bears_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:55:38.247614+00:00
-- url     : https://prove2.me/theorems/da88c1d2-62a9-5ac0-9e54-d639ee5f928b
-- title:
--   Lifts: bears iff
-- statement:
--   The Lifts construction uses the bears iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFrameBundleHom.lean#L103-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagFrameBundleHom.lean#L103-L140

import Mathlib
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFrameBundleHom
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagZ GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.FlagQ GlobalTheory.FlagQ.Lifts
variable {ι : Type} [Fintype ι] {N : ℕ}
variable {Y : Var ℚ}

theorem GlobalTheory.FlagQ.Lifts.bears_iff (j : Y.X ⟶ Fl ι N) (E' : Fr (ratOf Y) (fun _ : ι => N) (fun _ => N))
    (hE : ∀ y A', A' ∈ E'.S y ↔ IsFrame j y A') (φ : (proj ℚ 0).Fn →ₐ[ℚ] Y.Fn)
    (hφ : (ratOf (proj ℚ 0)).IsHom (ratOf Y) φ (toPt Y)) {K : Type} [Field K] (p : Sp K ⟶ Y.X)
    {A : Mat (fun _ : ι => N) (proj ℚ 0).Fn}
    (hA : Par 0 ((ratOf (proj ℚ 0)).O (toPt Y (p (IsLocalRing.closedPoint K)))).toSubring A)
    (h : Mat (fun _ : ι => N) K) (H : ι → GL (Fin N) K)
    (hH : ∀ τ, (H τ).1 = ((h * A.map ((ratOf (proj ℚ 0)).val (p ≫ toPt Y))) τ).transpose) :
    Bears E' φ A h p ↔ p ≫ j = flagPt Prod.fst Prod.snd H := by sorry

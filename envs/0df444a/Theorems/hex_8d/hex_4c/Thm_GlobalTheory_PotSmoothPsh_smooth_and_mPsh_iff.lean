-- Prove2me | Theorems.hex_8d.hex_4c.Thm_GlobalTheory_PotSmoothPsh_smooth_and_mPsh_iff
-- name    : GlobalTheory.PotSmoothPsh.smooth_and_mPsh_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:08:53.727822+00:00
-- url     : https://prove2.me/theorems/8d4c002a-ac60-544d-b8c7-a2ac42fba400
-- title:
--   Pot Smooth Psh: smooth and m Psh iff
-- statement:
--   The Pot Smooth Psh construction uses the smooth and m Psh iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricSmoothPshIffPotentialPsh.lean#L157-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricSmoothPshIffPotentialPsh.lean#L157-L164

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_37.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPotentialPositiveOnComponents
import Definitions.hex_44.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMetricOnLineGram
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_46.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricSmoothPshIffPotentialPsh
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
open Filter Topology GlobalTheory.ChartGlue
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PotSmoothPsh
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {e : ℕ} {M : Man e} (I : ManIs M Y) (a : Fin (M.n + 1)) {Δ : Y.Dv}

theorem GlobalTheory.PotSmoothPsh.smooth_and_mPsh_iff : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (e : ℕ) (M : Man e) (I : ManIs M Y),
    e = Y.dim → ∀ (Δ : Y.Dv) (a : Fin (M.n + 1)) (m : (cxSt F).Met Y (I.ε a) Δ) (Q : LocPot (M.X a)),
    IsPot (I.pt a) m Q → IsPotential (M.A a) Q →
    (cxSt F).mSmooth Y (I.ε a) Δ m ∧ ((cxSt F).mPsh Y (I.ε a) Δ m 0 ↔ IsPsh (M.A a) Q) := by sorry

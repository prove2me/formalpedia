-- Prove2me | Theorems.hex_c0.hex_b8.Thm_GlobalTheory_CompanionTheory_NormLB_normLB_res_g
-- name    : GlobalTheory.CompanionTheory.NormLB.normLB_res_g
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:29:55.014109+00:00
-- url     : https://prove2.me/theorems/c0b8d56a-2a3d-5b90-b63d-42a8837158aa
-- title:
--   Norm LB: norm LB res g
-- statement:
--   The Norm LB construction uses the norm LB res g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L203-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L203-L207

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_02.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescent
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormLB
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LBGerm
variable {X Y : Scheme.{0}} {L : LB X} {W W' : X.Opens}
variable (q : X ⟶ Y) (N : ∀ V : Y.Opens, Γ(X, q ⁻¹ᵁ V) →* Γ(Y, V))
variable {q N}

theorem GlobalTheory.CompanionTheory.NormLB.normLB_res_g (hN : NormRes q N) (hL : L.IsLB) (c c' : (normLB q N hL).ι) {T : Y.Opens}
    (h : T ≤ c.1 ⊓ c'.1) :
    Semi.res h ((normLB q N hL).g c c') = Units.map (N T)
      (c.2.div hL c'.2 (q ⁻¹ᵁ T) (q.preimage_mono (h.trans inf_le_left)) (q.preimage_mono (h.trans inf_le_right))) := by sorry

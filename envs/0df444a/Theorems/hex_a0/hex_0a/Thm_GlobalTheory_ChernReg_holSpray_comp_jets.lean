-- Prove2me | Theorems.hex_a0.hex_0a.Thm_GlobalTheory_ChernReg_holSpray_comp_jets
-- name    : GlobalTheory.ChernReg.holSpray_comp_jets
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:09:43.562012+00:00
-- url     : https://prove2.me/theorems/a00ae7e0-7c60-53e9-9863-b93d5c3f07e9
-- title:
--   Chern Reg: hol Spray comp jets
-- statement:
--   The Chern Reg construction uses the hol Spray comp jets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphic.lean#L49-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GeodesicJetHolomorphic.lean#L49-L60

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.ChernReg
variable {d : ℕ}

theorem GlobalTheory.ChernReg.holSpray_comp_jets (b : V d → Matrix (Fin d) (Fin d) ℂ) {m : ℕ} {G : (Fin (m + 1) → V d) → V d}
    {q : V d × V d} (hJ : DifferentiableAt ℝ (fun q => fun i : Fin (m + 1) => jet b i q) q)
    (hG : DifferentiableAt ℂ G (fun i : Fin (m + 1) => jet b i q)) :
    holSpray b (fun q => G (fun i : Fin (m + 1) => jet b i q)) q =
      fderiv ℂ G (fun i : Fin (m + 1) => jet b i q) (fun i : Fin (m + 1) => jet b (i + 1) q) := by sorry

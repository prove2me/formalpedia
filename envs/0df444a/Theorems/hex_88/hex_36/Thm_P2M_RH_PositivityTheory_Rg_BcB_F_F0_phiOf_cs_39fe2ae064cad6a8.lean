-- Prove2me | Theorems.hex_88.hex_36.Thm_P2M_RH_PositivityTheory_Rg_BcB_F_F0_phiOf_cs_39fe2ae064cad6a8
-- name    : P2M_RH_PositivityTheory_Rg_BcB_F_F0_phiOf_cs_39fe2ae064cad6a8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:54:36.100901+00:00
-- url     : https://prove2.me/theorems/88368471-f179-5cab-aa1a-fec6c4bfdb73
-- title:
--   P2 M RH Positivity Theory Rg Bc B F F0 phi Of cs 39fe2ae064cad6a8: P2 M RH Positivity Theory Rg Bc B F F0 phi Of cs 39fe2ae064cad6a8
-- statement:
--   The P2 M RH Positivity Theory Rg Bc B F F0 phi Of cs 39fe2ae064cad6a8 construction uses the P2 M RH Positivity Theory Rg Bc B F F0 phi Of cs 39fe2ae064cad6a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CasimirInfinity/CasInfOfIm.lean#L133-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CasimirInfinity/CasInfOfIm.lean#L133-L204

import Definitions.hex_00.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_IsMultZero
import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_ec.hex_b6.Def_Development_DiscreteGroups_PiInvariants_CasimirInfinity_CasInfOfIm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG
open PositivityTheory.RgTw (Mat G)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F0

theorem P2M_RH_PositivityTheory_Rg_BcB_F_F0_phiOf_cs_39fe2ae064cad6a8 {n : ℕ} [MeasurableSpace (G n)] (μ : Measure (G n)) (M : KMod n) (Tθ : M.V →L[ℂ] M.V)
    (k : Mat n → (M.V →L[ℂ] M.V)) (val : Inf n → ℂ) (T : ℝ) (h : IsMult μ M k val T) :
    Continuous (phiOf M Tθ k) ∧ HasCompactSupport (phiOf M Tθ k) := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«F0».«phiOf_cs» := P2M_RH_PositivityTheory_Rg_BcB_F_F0_phiOf_cs_39fe2ae064cad6a8

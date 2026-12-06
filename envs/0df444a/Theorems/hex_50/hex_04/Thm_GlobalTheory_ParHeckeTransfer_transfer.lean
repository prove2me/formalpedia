-- Prove2me | Theorems.hex_50.hex_04.Thm_GlobalTheory_ParHeckeTransfer_transfer
-- name    : GlobalTheory.ParHeckeTransfer.transfer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:13:32.309324+00:00
-- url     : https://prove2.me/theorems/5004b101-f18c-54b1-81e6-ea2a2b696616
-- title:
--   Par Hecke Transfer: transfer
-- statement:
--   The Par Hecke Transfer construction uses the transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LowerBlockParameterTransferInvariantPairing.lean#L19-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LowerBlockParameterTransferInvariantPairing.lean#L19-L119

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_d2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumRepsDatumEq
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Definitions.hex_bc.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeIdentityIntegral
import Definitions.hex_c9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GenValAddSegL
import Definitions.hex_b1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsParahoricAndIntegralGLDoubleCosetReps
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InSuppMulLeft
import Definitions.hex_c2.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmTwoTorusLeft
import Definitions.hex_f6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumNegIndic
import Definitions.hex_c3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumEqGenVal
import Definitions.hex_18.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerBlockParameterTransferInvariantPairing
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9b.hex_1b.Thm_GlobalTheory_Orb_IsFinFamily_transfer
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeTransfer

theorem GlobalTheory.ParHeckeTransfer.transfer : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (A D D' : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D'] (ϖ : kˣ), valuation k (ϖ : k) = uniformizer k → ∀ t : ℕ, Fintype.card D' = Fintype.card D + t → ∀ (ξ μS μT : kˣ →* ℂˣ), IsTame ξ → IsUnram (μS * ξ⁻¹) → IsUnram (μT * ξ⁻¹) → ∀ (W : Submodule ℂ (Matrix (A ⊕ D') (A ⊕ D) k → ℂ)) (hW : ∀ g h, ∀ u ∈ W, omTwo μS μT g h u ∈ W) (hΦ : datum ξ⁻¹ ∈ W) (X : Type) [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ (GL (A ⊕ D) k) X) (x : X) (B : Multiset ℂˣ), IsGen ρ ξ ϖ B x → ∀ (X' : Type) [AddCommGroup X'] [Module ℂ X'] (ρ' : Representation ℂ (GL (A ⊕ D') k) X') (b : W →ₗ[ℂ] X →ₗ[ℂ] X'), (∀ g h (u : W) y, b ⟨omTwo μS μT g h u, hW g h u u.2⟩ (ρ g y) = ρ' h (b u y)) → IsGen ρ' ξ ϖ (B.map (· * (μS ϖ * (μT ϖ)⁻¹)) + segL ϖ (μS ϖ) t) (b ⟨datum ξ⁻¹, hΦ⟩ x) := by sorry

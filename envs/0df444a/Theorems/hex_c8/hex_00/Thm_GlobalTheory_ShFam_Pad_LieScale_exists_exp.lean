-- Prove2me | Theorems.hex_c8.hex_00.Thm_GlobalTheory_ShFam_Pad_LieScale_exists_exp
-- name    : GlobalTheory.ShFam.Pad.LieScale.exists_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:10:44.391817+00:00
-- url     : https://prove2.me/theorems/c800d7c0-dd6d-5065-968a-cb716898e7d0
-- title:
--   Lie Scale: exists exp
-- statement:
--   The Lie Scale construction uses the exists exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSlopeBoundsFrames.lean#L110-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSlopeBoundsFrames.lean#L110-L139

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Definitions.hex_ae.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntOIsLocalRing
import Definitions.hex_b7.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeB
import Definitions.hex_b0.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeC
import Definitions.hex_c8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSlopeBoundsFrames
import Theorems.hex_ca.hex_89.Thm_GlobalTheory_QNorm_Defect_exists_exp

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.PullbackSections
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.LieScale

theorem GlobalTheory.ShFam.Pad.LieScale.exists_exp {K : Type} [Field K] [CharZero K] {p : ℕ} (hp : p.Prime) {γ : K} (h0 : γ ≠ 0)
    (hi : IsIntegral ℤ γ) : ∃ e : ℕ, ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C],
      ‖(p : C)‖ = (p : ℝ)⁻¹ → ∀ f : K →+* C, ‖f γ‖⁻¹ ≤ (p : ℝ) ^ e := by sorry

-- Prove2me | Theorems.hex_72.hex_c7.Thm_GlobalTheory_CuspDecay_exists_norm_le_height_pow
-- name    : GlobalTheory.CuspDecay.exists_norm_le_height_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:26:09.512426+00:00
-- url     : https://prove2.me/theorems/72c79861-1a8d-5bc3-8b46-128bff899c8c
-- title:
--   Cusp Decay: exists norm le height pow
-- statement:
--   The Cusp Decay construction uses the exists norm le height pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ExistsNormLeHeightPow.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ExistsNormLeHeightPow.lean#L72-L78

import Mathlib
import Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WordDerivatives
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspDecay
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}

theorem GlobalTheory.CuspDecay.exists_norm_le_height_pow (hθ : IsInfFam θ) {φ : GA D V → ℂ} (h : IsAutFunSm θ V φ) :
    ∃ (N : ℕ) (C : ℝ), ∀ g, ‖φ g‖ ≤ C * (height θ V g : ℝ) ^ N := by sorry

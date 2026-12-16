-- Prove2me | Theorems.hex_97.hex_12.Thm_GlobalTheory_ShFam_Hor_Mark_eventually_coord_eq
-- name    : GlobalTheory.ShFam.Hor.Mark.eventually_coord_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:29:31.431283+00:00
-- url     : https://prove2.me/theorems/97125d7e-2bc6-58d3-aef7-3eace9f869cc
-- title:
--   Mark: eventually coord eq
-- statement:
--   The Mark construction uses the eventually coord eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConstantPeriodMarkingUniversalCover.lean#L36-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConstantPeriodMarkingUniversalCover.lean#L36-L70

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_ba.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodsInFrameOffBoundaryStatement
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMarkingsDifferByLevelIsometryStatement
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstantPeriodMarkingUniversalCover
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
open GlobalTheory.HolHom Filter
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.Mark
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {r : ℕ}

theorem GlobalTheory.ShFam.Hor.Mark.eventually_coord_eq {B : Type} [TopologicalSpace B] {b₀ : B} {lam : B → Fin r → W} {t : B → Fin r → ℤ}
    (hl : ContinuousAt lam b₀) (hi : LinearIndependent ℝ (lam b₀))
    (ht : ContinuousAt (fun b => ∑ m, t b m • lam b m) b₀) : ∀ᶠ b in 𝓝 b₀, t b = t b₀ := by sorry

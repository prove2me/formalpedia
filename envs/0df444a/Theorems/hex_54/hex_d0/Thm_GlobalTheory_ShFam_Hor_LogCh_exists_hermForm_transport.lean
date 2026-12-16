-- Prove2me | Theorems.hex_54.hex_d0.Thm_GlobalTheory_ShFam_Hor_LogCh_exists_hermForm_transport
-- name    : GlobalTheory.ShFam.Hor.LogCh.exists_hermForm_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:13:35.968861+00:00
-- url     : https://prove2.me/theorems/54d00707-de69-5d23-adc8-293d3af43149
-- title:
--   Log Ch: exists herm Form transport
-- statement:
--   The Log Ch construction uses the exists herm Form transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExponentialKernelLatticeRiemannFormOffBoundary.lean#L49-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExponentialKernelLatticeRiemannFormOffBoundary.lean#L49-L69

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_03.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodsInFrameOffBoundary
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompat
import Definitions.hex_e9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModuliConsequenceOfAbelianSchemeLaws
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_be.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PushExLeft
import Definitions.hex_e8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExponentialModelFiberOfUniformisationExpStatement
import Definitions.hex_90.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolomorphicUniformisationExpModelFiberStatement
import Definitions.hex_cc.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpModelFiberEqOneIffMemPeriodLatticeStatement
import Definitions.hex_49.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilPairingExpModelFiberEqAlternatingFormStatement
import Definitions.hex_0b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelLatticeRiemannFormOffBoundary
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh

theorem GlobalTheory.ShFam.Hor.LogCh.exists_hermForm_transport : ∀ (g g' : ℕ) (L : (Fin g' → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (Hm₀ : Matrix (Fin g') (Fin g') ℂ), Hm₀.IsHermitian → (∀ z : Fin g' → ℂ, z ≠ 0 → 0 < (hermForm Hm₀ z z).re) → ∃ Hm : Matrix (Fin g) (Fin g) ℂ, Hm.IsHermitian ∧ (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) ∧ ∀ v w, hermForm Hm (L v) (L w) = hermForm Hm₀ v w := by sorry

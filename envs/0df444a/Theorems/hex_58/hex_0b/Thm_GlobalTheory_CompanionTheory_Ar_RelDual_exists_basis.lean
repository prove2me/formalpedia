-- Prove2me | Theorems.hex_58.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_RelDual_exists_basis
-- name    : GlobalTheory.CompanionTheory.Ar.RelDual.exists_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:40:32.314279+00:00
-- url     : https://prove2.me/theorems/580b9b20-91b2-5cbb-af5f-3d0a0a031622
-- title:
--   Rel Dual: exists basis
-- statement:
--   The Rel Dual construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualBasisTraceLogNorm.lean#L279-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualBasisTraceLogNorm.lean#L279-L353

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_7d.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealPadicGeneratorLogNormStatement
import Definitions.hex_c5.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCoordinate
import Definitions.hex_e1.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualBasisTraceLogNorm
import Theorems.hex_0b.hex_12.Thm_Formalism_L2_Pj_FJ_exists_basis
import Theorems.hex_bf.hex_26.Thm_GlobalTheory_QuadraticZeta_exists_basis
import Theorems.hex_58.hex_cc.Thm_GlobalTheory_SectionLimit_exists_basis
import Theorems.hex_4c.hex_fe.Thm_GlobalTheory_TateSeq_exists_basis
import Theorems.hex_a8.hex_fc.Thm_GlobalTheory_VVRank_exists_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RelDual
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.Ar.RelDual.exists_basis (H : Host E) (ℓ f : ℕ) (b : Fin f → 𝓞 E) (h : IsLocBasis (Ord H) ℓ b) :
    ∃ B : Module.Basis (Fin f) (Kf H) E, ∀ k, B k = (b k : E) := by sorry

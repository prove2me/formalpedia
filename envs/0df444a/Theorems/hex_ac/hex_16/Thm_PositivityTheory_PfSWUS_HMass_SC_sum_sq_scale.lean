-- Prove2me | Theorems.hex_ac.hex_16.Thm_PositivityTheory_PfSWUS_HMass_SC_sum_sq_scale
-- name    : PositivityTheory.PfSWUS.HMass.SC.sum_sq_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:26:13.115205+00:00
-- url     : https://prove2.me/theorems/ac165dff-99b7-5274-b928-b816f8ee8ebb
-- title:
--   SC: sum sq scale
-- statement:
--   The SC construction uses the sum sq scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/LowRankSiegelDensities/SharpCount.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/LowRankSiegelDensities/SharpCount.lean#L38-L52

import Definitions.hex_c2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_OneVecBinaryMassOf
import Definitions.hex_03.hex_e6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteFieldQuadraticFormPointCount
import Definitions.hex_04.hex_2d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_SharpCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix ComplexConjugate
noncomputable section
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.HMass PositivityTheory.PfSWUS.HMass.SC
open GlobalTheory.CompanionTheory.SW.QuadricCount
variable {k : Type} [Field k] [Fintype k] [DecidableEq k]

theorem PositivityTheory.PfSWUS.HMass.SC.sum_sq_scale (hF : ringChar k ≠ 2) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (a t : k) (ha : a ≠ 0)
    (ht : t ≠ 0) :
    ∑ y : k, ψ (t * a * y ^ 2) = (quadraticChar k t : ℂ) * ∑ y : k, ψ (a * y ^ 2) := by sorry

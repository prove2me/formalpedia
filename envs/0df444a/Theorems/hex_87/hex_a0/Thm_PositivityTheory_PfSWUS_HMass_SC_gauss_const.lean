-- Prove2me | Theorems.hex_87.hex_a0.Thm_PositivityTheory_PfSWUS_HMass_SC_gauss_const
-- name    : PositivityTheory.PfSWUS.HMass.SC.gauss_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:42.253383+00:00
-- url     : https://prove2.me/theorems/87a07b34-f2dc-5d12-a913-61db5dc457b7
-- title:
--   SC: gauss const
-- statement:
--   The SC construction uses the gauss const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/LowRankSiegelDensities/SharpCount.lean#L61-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/LowRankSiegelDensities/SharpCount.lean#L61-L132

import Definitions.hex_c2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_OneVecBinaryMassOf
import Definitions.hex_03.hex_e6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteFieldQuadraticFormPointCount
import Definitions.hex_04.hex_2d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_SharpCount
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem PositivityTheory.PfSWUS.HMass.SC.gauss_const (hF : ringChar k ≠ 2) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) {M : ℕ}
    (hM : Fintype.card ι = 2 * M) (B : Matrix ι ι k) (hB : B.IsSymm) (hdet : B.det ≠ 0) (t : k)
    (ht : t ≠ 0) :
    ∑ x, ψ (t * quadForm B x) = ∑ x, ψ (1 * quadForm B x) := by sorry

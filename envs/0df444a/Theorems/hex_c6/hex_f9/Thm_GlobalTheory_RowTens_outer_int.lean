-- Prove2me | Theorems.hex_c6.hex_f9.Thm_GlobalTheory_RowTens_outer_int
-- name    : GlobalTheory.RowTens.outer_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:13:40.597423+00:00
-- url     : https://prove2.me/theorems/c6f983d4-7b56-5e9b-852b-02e45e98899a
-- title:
--   Row Tens: outer int
-- statement:
--   The Row Tens construction uses the outer int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DefinitePeriodDependsOnProductFunction.lean#L105-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DefinitePeriodDependsOnProductFunction.lean#L105-L108

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_01.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestDefinitePeriodChangeOfMeasures
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefOfNode
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialisedUniversalSeriesEqTwistedThetaSeries
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_92.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefinitePeriodDependsOnProductFunction
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped ComplexOrder
open GlobalTheory GlobalTheory.RowTens
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable (W : G.Weil) (t : T)
variable {j : ℕ} (hj : j + 2 ≤ D.R.m)
  {C : WO (G.V (.top j)) (G.V (.top (j + 1))) → WO (G.V (.top (j + 1))) (G.V (.top (j + 1 + 1))) → ℂ} (hC : IsBiTheta W.ψ _ _ _ C)
include hj hC
variable {M : Vol G} (h0 : Nice M (.top j)) {φ : Fn G (.top j)} (hφ : GlobalTheory.Unf.IsContAut _ φ)
include h0 hφ
variable (h1 : Nice M (.top (j + 1)))
include h1

theorem GlobalTheory.RowTens.outer_int (h₂) : IntegrableOn (fun h₁ => ∫ h₀ in M.fd (.top j), φ h₀ * bker W t j C h₀ h₁ h₂ ∂M.ν (.top j))
    (M.fd (.top (j + 1))) (M.ν (.top (j + 1))) := by sorry

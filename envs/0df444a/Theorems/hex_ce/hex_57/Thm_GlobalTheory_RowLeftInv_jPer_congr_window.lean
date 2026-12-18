-- Prove2me | Theorems.hex_ce.hex_57.Thm_GlobalTheory_RowLeftInv_jPer_congr_window
-- name    : GlobalTheory.RowLeftInv.jPer_congr_window
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:19:40.244502+00:00
-- url     : https://prove2.me/theorems/ce571da6-0bd7-5d66-96a3-39add480b26a
-- title:
--   Row Left Inv: j Per congr window
-- statement:
--   The Row Left Inv construction uses the j Per congr window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InnermostIntegrandLeftPeriodInvariantLargeDepth.lean#L177-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InnermostIntegrandLeftPeriodInvariantLargeDepth.lean#L177-L206

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_40.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QEqColPer
import Definitions.hex_45.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatBFSource
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnermostIntegrandLeftPeriodInvariantLargeDepth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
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
open GlobalTheory GlobalTheory.RowLeftInv
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable (W : G.Weil) {t : T} {M : GlobalTheory.FunObj.Vol G} (hM : M.Is t)
omit hM

theorem GlobalTheory.RowLeftInv.jPer_congr_window (M : GlobalTheory.FunObj.Vol G) (t : T) (C C' : BiFam G) (F : Fn G (.grid D.R.m D.R.m)) (k : ℕ)
    (hk4 : k + 1 + 1 + 2 ≤ D.R.m) (hC : ∀ i, Even i → i ≠ k → i ≠ k + 1 + 1 → C i = C' i)
    (hpres : ∀ i, Even i → i < k → ∀ ψ : GA D (G.V (.top i)) → ℂ, GlobalTheory.Unf.IsContAut _ ψ →
      GlobalTheory.Unf.IsContAut _ (biL W M t i ψ (C i)))
    (hwin : ∀ ψ : GA D (G.V (.top k)) → ℂ, GlobalTheory.Unf.IsContAut _ ψ →
      biL W M t (k + 1 + 1) (biL W M t k ψ (C k)) (C (k + 1 + 1)) =
        biL W M t (k + 1 + 1) (biL W M t k ψ (C' k)) (C' (k + 1 + 1))) :
    ∀ (σ j : ℕ) (hj : j + 2 * σ + 2 = D.R.m) (φ : Fn G (.top j)), Even j → Even k → j ≤ k → GlobalTheory.Unf.IsContAut _ φ →
      jPer W M t C F σ j hj φ = jPer W M t C' F σ j hj φ
  := by sorry

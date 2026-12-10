-- Prove2me | Theorems.hex_4c.hex_d7.Thm_GlobalTheory_RowChain_perp_diag
-- name    : GlobalTheory.RowChain.perp_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T14:43:38.048655+00:00
-- url     : https://prove2.me/theorems/4cd7250b-2aaf-5f01-a35d-dd7c7438daa8
-- title:
--   Row Chain: perp diag
-- statement:
--   The Row Chain construction uses the perp diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlagGenDiag.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlagGenDiag.lean#L43-L52

import Mathlib
import Definitions.hex_1e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowBesZeroE
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_b8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumDescendsToWittCore
import Definitions.hex_61.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastTwoStepsDoubleLiftPeriodEqIntegral
import Definitions.hex_b6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagGenDiag
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR Formalism.IndefR.Links GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.ChiGrid GlobalTheory.Unf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowChain
variable {D : D7}
variable {S S₀ : HSp D} {ρ : ℕ}

theorem GlobalTheory.RowChain.perp_diag {e : Matrix (Fin S.rank) (Fin ρ) D.host.E} (l : Fin ρ → D.host.E) (hl : ∀ a, l a ≠ 0)
    (x : Fin S.rank → D.host.E) (hx : ((e * diagonal l)ᴴ * S.gram).mulVec x = 0) : (eᴴ * S.gram).mulVec x = 0 := by sorry

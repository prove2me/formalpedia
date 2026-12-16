-- Prove2me | Theorems.hex_a9.hex_b7.Thm_GlobalTheory_RowChain_castSch_theta
-- name    : GlobalTheory.RowChain.castSch_theta
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:01:36.03849+00:00
-- url     : https://prove2.me/theorems/a9b78c0e-0e88-54a7-a254-108c2540bacd
-- title:
--   Row Chain: cast Sch theta
-- statement:
--   The Row Chain construction uses the cast Sch theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsWeilDatumAnisotropicKernelPair.lean#L133-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsWeilDatumAnisotropicKernelPair.lean#L133-L136

import Mathlib
import Definitions.hex_1e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowBesZeroE
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_b8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumDescendsToWittCore
import Definitions.hex_61.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastTwoStepsDoubleLiftPeriodEqIntegral
import Definitions.hex_b6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagGenDiag
import Definitions.hex_bd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilDatumAnisotropicKernelPair
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open GlobalTheory.FunObj GlobalTheory.RowUnf
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) (Wl : G.Weil) (t : T) (M : Vol G)

theorem GlobalTheory.RowChain.castSch_theta {ψ : AddChar (AF D.host.F) ℂ} {V : HSp D} {n n' : ℕ} (h : n = n') {f : WO V (G.V (.grid D.R.m n)) → ℂ}
    (hf : IsThetaFunO ψ V _ f) : IsThetaFunO ψ V (G.V (.grid D.R.m n')) (castSch G h f) := by sorry

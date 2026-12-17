-- Prove2me | Theorems.hex_ad.hex_b3.Thm_P2M_GlobalTheory_RowChain_TopPer_diagI_mul__4a6840577c68
-- name    : P2M_GlobalTheory_RowChain_TopPer_diagI_mul__4a6840577c68
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:40:21.566052+00:00
-- url     : https://prove2.me/theorems/adb3d106-a66b-59a7-a16a-befe0d2f7215
-- title:
--   P2 M Global Theory Row Chain Top Per diag I mul  4a6840577c68: P2 M Global Theory Row Chain Top Per diag I mul  4a6840577c68
-- statement:
--   The P2 M Global Theory Row Chain Top Per diag I mul  4a6840577c68 construction uses the P2 M Global Theory Row Chain Top Per diag I mul  4a6840577c68 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselPeriodCorankOneLessEqTopBesselLevelPeriod.lean#L56-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselPeriodCorankOneLessEqTopBesselLevelPeriod.lean#L56-L59

import Mathlib
import Definitions.hex_bd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilDatumAnisotropicKernelPair
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
import Definitions.hex_52.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodCorankOneLessEqTopBesselLevelPeriod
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
open Formalism.IndefR Formalism.IndefR.Links Formalism.L2.DIV GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowChain GlobalTheory.RowChain.TopPer
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.RowUnf
variable {D : D7} {A B : HSp D} {c : ℕ}
variable {S S₀ : HSp D} {σ : ℕ} (d1 : HypDec S S₀ σ) (l : Fin σ → D.host.E)

theorem P2M_GlobalTheory_RowChain_TopPer_diagI_mul__4a6840577c68 (hl : ∀ a, l a ≠ 0) :
    (diagonal fun a => incA D (l a)⁻¹) ⬝ (diagonal fun a => incA D (l a)) = (1 : Mx D σ σ) := by sorry

alias «GlobalTheory».«RowChain».«TopPer».«diagI_mul'» := P2M_GlobalTheory_RowChain_TopPer_diagI_mul__4a6840577c68

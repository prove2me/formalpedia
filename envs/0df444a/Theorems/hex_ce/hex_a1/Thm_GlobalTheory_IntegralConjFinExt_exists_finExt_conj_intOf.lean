-- Prove2me | Theorems.hex_ce.hex_a1.Thm_GlobalTheory_IntegralConjFinExt_exists_finExt_conj_intOf
-- name    : GlobalTheory.IntegralConjFinExt.exists_finExt_conj_intOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:54:45.866358+00:00
-- url     : https://prove2.me/theorems/cea1d7bd-73f7-5d04-a337-73154f55931d
-- title:
--   Integral Conj Fin Ext: exists fin Ext conj int Of
-- statement:
--   The Integral Conj Fin Ext construction uses the exists fin Ext conj int Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinExtConjIntOf.lean#L71-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinExtConjIntOf.lean#L71-L137

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_0e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsConjIntegral
import Definitions.hex_13.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingEquivFinExtIntegersPadicIntOf
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_d4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinExtConjIntOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.IntegralConjFinExt
open Matrix
set_option maxHeartbeats 1600000

theorem GlobalTheory.IntegralConjFinExt.exists_finExt_conj_intOf : ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] (a : ℕ) (ρ : Γ →* GL (Fin a) (PadicAlgCl l)), Continuous (fun g => ((ρ g : GL (Fin a) (PadicAlgCl l)) : Matrix (Fin a) (Fin a) (PadicAlgCl l))) → ∃ (L : Loc.FinExt l) (P : GL (Fin a) (PadicAlgCl l)), ∀ g i k, ((P⁻¹ * ρ g * P : GL (Fin a) (PadicAlgCl l)) : Matrix (Fin a) (Fin a) (PadicAlgCl l)) i k ∈ Formalism.L2.TwC.intOf l L.1 := by sorry

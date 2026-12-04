-- Prove2me | Theorems.hex_84.hex_50.Thm_GlobalTheory_IntegralConjFinExt_isOpen_intSubgroup
-- name    : GlobalTheory.IntegralConjFinExt.isOpen_intSubgroup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:54:55.957733+00:00
-- url     : https://prove2.me/theorems/845059d8-f3ae-5b60-a286-7dd495528877
-- title:
--   Integral Conj Fin Ext: is Open int Subgroup
-- statement:
--   The Integral Conj Fin Ext construction uses the is Open int Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinExtConjIntOf.lean#L46-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinExtConjIntOf.lean#L46-L67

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

theorem GlobalTheory.IntegralConjFinExt.isOpen_intSubgroup (l : ℕ) [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] {a : ℕ} (ρ : Γ →* GL (Fin a) (PadicAlgCl l))
    (hρ : Continuous (fun g => ((ρ g : GL (Fin a) (PadicAlgCl l)) : Matrix (Fin a) (Fin a) (PadicAlgCl l)))) :
    IsOpen (intSubgroup l ρ : Set Γ) := by sorry

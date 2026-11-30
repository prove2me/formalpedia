-- Prove2me | Theorems.hex_91.hex_9a.Thm_GlobalTheory_CongTop_smul_mem_nhds
-- name    : GlobalTheory.CongTop.smul_mem_nhds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:52:01.702119+00:00
-- url     : https://prove2.me/theorems/919a27f8-65d5-4265-ad87-3d021c9bb820
-- title:
--   Cong Top: smul mem nhds
-- statement:
--   The Cong Top construction uses the smul mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelicUnitaryCongruenceTopology.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteAdelicUnitaryCongruenceTopology.lean#L63-L68

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_eb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFiniteAdeleCompleteSeparated
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongTop
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
  {S : Type} [CommRing S] [Algebra S A]
variable [TopologicalSpace A] [IsTopologicalRing A]

theorem GlobalTheory.CongTop.smul_mem_nhds {Λ : Submodule S (n → A)} (ho : IsOpen (Λ : Set (n → A))) {a : A}
    (ha : IsUnit a) : {w | ∃ z ∈ Λ, w = a • z} ∈ 𝓝 (0 : n → A) := by sorry

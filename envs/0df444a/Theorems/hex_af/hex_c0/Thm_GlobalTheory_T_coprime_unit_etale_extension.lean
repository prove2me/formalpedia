-- Prove2me | Theorems.hex_af.hex_c0.Thm_GlobalTheory_T_coprime_unit_etale_extension
-- name    : GlobalTheory.T.coprime_unit_etale_extension
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:17:21.852087+00:00
-- url     : https://prove2.me/theorems/afc005bb-f26b-4aef-8757-8a438c73e8eb
-- title:
--   T: coprime unit etale extension
-- statement:
--   The T construction uses the coprime unit etale extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoprimeUnitEtaleExtension.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoprimeUnitEtaleExtension.lean#L10-L11

import Mathlib
import Definitions.hex_f2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitPowerOnExcisionNeighbourhood
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_96.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExcisionNbhdAdjoinRootStatement
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdTransStatement
import Definitions.hex_2e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdAwayStatement
import Definitions.hex_bb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosedStatement
import Definitions.hex_b0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoprimeUnitEtaleExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coprime_unit_etale_extension : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B] (q : ℕ), IsUnit (q : k) → ∀ f g : B, g ≠ 0 → ∀ (u : (Localization.Away (f * g))ˣ) (t n' d' : B), IsCoprime g n' → IsCoprime g d' → (u : Localization.Away (f * g)) * algebraMap B (Localization.Away (f * g)) (t ^ q * d') = algebraMap B (Localization.Away (f * g)) n' → ∃ (C : Type) (_ : CommRing C) (_ : Algebra B C), IsExcisionNbhd B C g ∧ ∃ v' : (Localization.Away (algebraMap B C (f * g)))ˣ, Localization.awayMap (algebraMap B C) (f * g) (u : Localization.Away (f * g)) = (v' : Localization.Away (algebraMap B C (f * g))) ^ q := by sorry

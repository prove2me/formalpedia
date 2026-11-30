-- Prove2me | Theorems.hex_65.hex_1c.Thm_P2M_GlobalTheory_CompanionTheory_Ar_HtJoin_ratio__e6d71ae70af4
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_HtJoin_ratio__e6d71ae70af4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:37:20.832838+00:00
-- url     : https://prove2.me/theorems/651cbd59-87f1-502c-b0d8-de8790b2dff3
-- title:
--   P2 M Global Theory Companion Theory Ar Ht Join ratio  e6d71ae70af4: P2 M Global Theory Companion Theory Ar Ht Join ratio  e6d71ae70af4
-- statement:
--   The P2 M Global Theory Companion Theory Ar Ht Join ratio  e6d71ae70af4 construction uses the P2 M Global Theory Companion Theory Ar Ht Join ratio  e6d71ae70af4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L100-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteExtensionCoordsCompare.lean#L100-L107

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_d8.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModelNonempty
import Definitions.hex_7f.hex_6b.Def_Development_WeilBound_CoreStatements_VolumeEquality_RegularFunctionChartAdjoin
import Definitions.hex_36.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueDominatingMapStatement
import Definitions.hex_01.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNormalisationStatement
import Definitions.hex_91.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteExtensionCoordsCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtJoin
variable {X Y : Scheme.{0}} {Ω : Type} [Field Ω] {κ κ₁ κ₂ κ₃ : Type} {s : κ → Ω} {u₁ : κ₁ → Ω} {u₂ : κ₂ → Ω} {u₃ : κ₃ → Ω}
  {π₁ : κ → κ₁} {π₂ : κ → κ₂} {π₃ : κ → κ₃}

theorem P2M_GlobalTheory_CompanionTheory_Ar_HtJoin_ratio__e6d71ae70af4 (hs : ∀ c, s c = u₁ (π₁ c) * u₂ (π₂ c) * u₃ (π₃ c))
    (ho : ∀ c₁ c₂ c₃, ∃ c, π₁ c = c₁ ∧ π₂ c = c₂ ∧ π₃ c = c₃) {c : κ} (h : s c ≠ 0) (j : κ₃) :
    ∃ c', s c' / s c = u₃ j / u₃ (π₃ c) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«HtJoin».«ratio₃» := P2M_GlobalTheory_CompanionTheory_Ar_HtJoin_ratio__e6d71ae70af4

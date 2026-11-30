-- Prove2me | Theorems.hex_8a.hex_4e.Thm_UpperTheory_V_AlgebraTools_isQuasiRegularSeq_iff_qRegAt
-- name    : UpperTheory.V.AlgebraTools.isQuasiRegularSeq_iff_qRegAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:52:55.127915+00:00
-- url     : https://prove2.me/theorems/8a4e859e-703d-4a12-ad4e-89dd0847e94c
-- title:
--   Algebra Tools: is Quasi Regular Seq iff q Reg At
-- statement:
--   The Algebra Tools construction uses the is Quasi Regular Seq iff q Reg At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/UltraDefs.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/UltraDefs.lean#L95-L98

import Mathlib
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {R : Type} [CommRing R] {σ : Type} [Finite σ]

theorem UpperTheory.V.AlgebraTools.isQuasiRegularSeq_iff_qRegAt (M : Type) [AddCommGroup M] [Module R M] (y : σ → R) :
    GlobalTheory.IsQuasiRegularSeq M y ↔ ∀ a, QRegAt M y ⊥ a := by sorry

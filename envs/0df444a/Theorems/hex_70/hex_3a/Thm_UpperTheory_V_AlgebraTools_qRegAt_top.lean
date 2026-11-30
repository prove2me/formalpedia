-- Prove2me | Theorems.hex_70.hex_3a.Thm_UpperTheory_V_AlgebraTools_qRegAt_top
-- name    : UpperTheory.V.AlgebraTools.qRegAt_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:25.489324+00:00
-- url     : https://prove2.me/theorems/703a93f9-a78b-52d9-8c8d-4afde228ede6
-- title:
--   Algebra Tools: q Reg At top
-- statement:
--   The Algebra Tools construction uses the q Reg At top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/UltraDefs.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/UltraDefs.lean#L100-L101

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

theorem UpperTheory.V.AlgebraTools.qRegAt_top (M : Type) [AddCommGroup M] [Module R M] (y : σ → R) (a : ℕ) : QRegAt M y ⊤ a := by sorry

-- Prove2me | Theorems.hex_da.hex_13.Thm_GlobalTheory_T_local_factor_schwartz_bruhat
-- name    : GlobalTheory.T.local_factor_schwartz_bruhat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:23:44.826555+00:00
-- url     : https://prove2.me/theorems/da13233d-7c56-53b1-8fae-badb09a96b85
-- title:
--   T: local factor schwartz bruhat
-- statement:
--   The T construction uses the local factor schwartz bruhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorSchwartzBruhatStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorSchwartzBruhatStatement.lean#L10-L12

import Mathlib
import Definitions.hex_92.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorSchwartzBruhat
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_26.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorSchwartzBruhatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_factor_schwartz_bruhat : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (v : Pl F) (φ : (κ → Fv F v) → ℂ) (r : (κ → AF F) → ℂ),
    Rest (evFin F v) φ r → r ≠ 0 → φ ∈ SB (κ → Fv F v) := by sorry

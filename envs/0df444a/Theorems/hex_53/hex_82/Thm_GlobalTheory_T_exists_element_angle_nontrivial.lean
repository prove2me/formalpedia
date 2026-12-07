-- Prove2me | Theorems.hex_53.hex_82.Thm_GlobalTheory_T_exists_element_angle_nontrivial
-- name    : GlobalTheory.T.exists_element_angle_nontrivial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:06:26.104937+00:00
-- url     : https://prove2.me/theorems/5382033d-becd-5f52-bb6a-c574a5d98b58
-- title:
--   T: exists element angle nontrivial
-- statement:
--   The T construction uses the exists element angle nontrivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsElementAngleNontrivialStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsElementAngleNontrivialStatement.lean#L13-L14

import Mathlib
import Definitions.hex_1b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsElementAngleNontrivial
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsElementAngleNontrivialStatement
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
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_element_angle_nontrivial : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (τ : E →+* ℂ) (κ : ℕ), 0 < κ → ∃ ξ : E, ξ ≠ 0 ∧ (τ ξ / (‖τ ξ‖ : ℂ)) ^ κ ≠ 1 := by sorry

-- Prove2me | Theorems.hex_a2.hex_ce.Thm_GlobalTheory_PlaneBasis_skip_lt
-- name    : GlobalTheory.PlaneBasis.skip_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:12:53.649638+00:00
-- url     : https://prove2.me/theorems/a2ce268b-2a04-5403-9fdd-1b3291e6db15
-- title:
--   Plane Basis: skip lt
-- statement:
--   The Plane Basis construction uses the skip lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlaceBasisHyperbolicPlaneComplement.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlaceBasisHyperbolicPlaneComplement.lean#L65-L66

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceBasisHyperbolicPlaneComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.PlaneBasis

theorem GlobalTheory.PlaneBasis.skip_lt {i₀ i₁ n₁ : ℕ} {j : ℕ} (hj : j < n₁) : skip i₀ i₁ j < n₁ + 2 := by sorry

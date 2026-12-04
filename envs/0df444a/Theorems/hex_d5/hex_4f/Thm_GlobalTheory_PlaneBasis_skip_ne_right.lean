-- Prove2me | Theorems.hex_d5.hex_4f.Thm_GlobalTheory_PlaneBasis_skip_ne_right
-- name    : GlobalTheory.PlaneBasis.skip_ne_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:12:27.498172+00:00
-- url     : https://prove2.me/theorems/d54f17f9-8cd9-5171-9c5c-3aa8bc0e09fd
-- title:
--   Plane Basis: skip ne right
-- statement:
--   The Plane Basis construction uses the skip ne right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlaceBasisHyperbolicPlaneComplement.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlaceBasisHyperbolicPlaneComplement.lean#L62-L63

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

theorem GlobalTheory.PlaneBasis.skip_ne_right {i₀ i₁ : ℕ} (h : i₀ < i₁) (j : ℕ) : skip i₀ i₁ j ≠ i₁ := by sorry

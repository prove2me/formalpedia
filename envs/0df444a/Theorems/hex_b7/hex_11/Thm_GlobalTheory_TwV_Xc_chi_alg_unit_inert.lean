-- Prove2me | Theorems.hex_b7.hex_11.Thm_GlobalTheory_TwV_Xc_chi_alg_unit_inert
-- name    : GlobalTheory.TwV.Xc.chi_alg_unit_inert
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:46:41.658108+00:00
-- url     : https://prove2.me/theorems/b7115a0a-4ba2-511f-9345-811ec1473ab3
-- title:
--   Xc: chi alg unit inert
-- statement:
--   The Xc construction uses the chi alg unit inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChiAlgUnitInert.lean#L21-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChiAlgUnitInert.lean#L21-L58

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_55.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInertStatement
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_9c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiAlgUnitInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc

theorem GlobalTheory.TwV.Xc.chi_alg_unit_inert : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (χ : TaylorLogMetric.IdE D → ℂ),
    TaylorLogMetric.IsChi D χ → p ≠ 2 → GL3Theta.InertK D p → ∀ 𝔞 : TaylorLogMetric.IdE D, TaylorLogMetric.N1 D 𝔞 →
      χ 𝔞 ∈ TaylorLogMetric.Qbar ∧ χ 𝔞 ≠ 0 ∧ ‖TaylorLogMetric.lamC lam (χ 𝔞)‖ = 1 := by sorry

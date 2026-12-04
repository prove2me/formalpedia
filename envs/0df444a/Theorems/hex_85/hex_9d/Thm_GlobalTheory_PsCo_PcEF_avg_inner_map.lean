-- Prove2me | Theorems.hex_85.hex_9d.Thm_GlobalTheory_PsCo_PcEF_avg_inner_map
-- name    : GlobalTheory.PsCo.PcEF.avg_inner_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:52:37.471606+00:00
-- url     : https://prove2.me/theorems/859df4a0-0e8e-5e03-b114-1ac0253b5786
-- title:
--   Pc EF: avg inner map
-- statement:
--   The Pc EF construction uses the avg inner map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TracePairingNonzeroIntertwiner.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TracePairingNonzeroIntertwiner.lean#L19-L20

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_cf.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TracePairingNonzeroIntertwiner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism.REAL (KG toMK muK)
open GlobalTheory.PsCo.Pc1 (Mat)
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
variable {n : ℕ} {ε : Fin n → Bool}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]

theorem GlobalTheory.PsCo.PcEF.avg_inner_map {T : W →L[ℂ] W} (hT : ∀ v, ‖T v‖ = ‖v‖) (x y : W) : ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ := by sorry

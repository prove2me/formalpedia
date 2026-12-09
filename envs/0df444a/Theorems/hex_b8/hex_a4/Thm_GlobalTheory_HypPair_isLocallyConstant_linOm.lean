-- Prove2me | Theorems.hex_b8.hex_a4.Thm_GlobalTheory_HypPair_isLocallyConstant_linOm
-- name    : GlobalTheory.HypPair.isLocallyConstant_linOm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T00:10:26.267197+00:00
-- url     : https://prove2.me/theorems/b8a46e89-afff-54bf-a71e-12ebb4fa0228
-- title:
--   Hyp Pair: is Locally Constant lin Om
-- statement:
--   The Hyp Pair construction uses the is Locally Constant lin Om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L394-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocallyConstantLinOm.lean#L394-L413

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_5d.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCoinvQuotEmpty
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagCoIsotropic
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatAnyCharacter
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM GlobalTheory.LinPair MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.HypPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Invertible (2 : k)]
  {E : Type} [Field E] [Algebra k E] {c : E →ₐ[k] E} {δ : E} {ψ : AddChar k ℂ}
omit [Invertible (2 : k)]

theorem GlobalTheory.HypPair.isLocallyConstant_linOm [TopologicalSpace E] [IsModuleTopology k E] (hq : IsQuad c δ)
    (e : (Fin 2 → E) ≃ₗ[k] (Fin 4 → k)) (J : Matrix (Fin 2) (Fin 2) E) {φ : (Fin 4 → k) → ℂ} (hφ : φ ∈ SB (Fin 4 → k)) :
    IsLocallyConstant fun h : UG c J => linOm e J h φ := by sorry

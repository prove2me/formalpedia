-- Prove2me | Theorems.hex_a6.hex_5b.Thm_GlobalTheory_Orb_sum_character_mul
-- name    : GlobalTheory.Orb.sum_character_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:45:33.07078+00:00
-- url     : https://prove2.me/theorems/a65b8a90-4470-5c28-950c-8fb75670a5be
-- title:
--   Orb: sum character mul
-- statement:
--   The Orb construction uses the sum character mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralMulRightOfCompact.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralMulRightOfCompact.lean#L78-L85

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_60.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralMulRightOfCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.SplitWeil GlobalTheory.PRep GlobalTheory.LocGL
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {K Q V W : Type} [Group K] [Group Q] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {κ : Representation ℂ K V} {r : K →* Q}

theorem GlobalTheory.Orb.sum_character_mul [Fintype Q] [FiniteDimensional ℂ W] {τ : Representation ℂ Q W} (hτ : τ.IsIrreducible)
    (h : Q) : ((Module.finrank ℂ W : ℂ) / Fintype.card Q) * ∑ q, τ.character q * τ.character (q⁻¹ * h) =
      τ.character h := by sorry

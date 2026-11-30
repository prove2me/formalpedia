-- Prove2me | Theorems.hex_8f.hex_23.Thm_GlobalTheory_T_unitaryGroup_neg_form_compatible
-- name    : GlobalTheory.T.unitaryGroup_neg_form_compatible
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:52:52.667505+00:00
-- url     : https://prove2.me/theorems/8f23f07d-4853-5248-84e2-732c2726c32a
-- title:
--   T: unitary Group neg form compatible
-- statement:
--   The T construction uses the unitary Group neg form compatible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryGroupNegFormCompatibleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryGroupNegFormCompatibleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryGroupNegFormCompatible
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryGroupNegFormCompatibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitaryGroup_neg_form_compatible : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (M : ℕ) (J J' : Matrix (Fin M) (Fin M) E), J' = -J → ∃ φ : HA (AF F) σ J ≃ₜ* HA (AF F) σ J', (∀ h, HA.mat (AF F) σ J' (φ h) = HA.mat (AF F) σ J h) ∧ (∀ h, h ∈ HFinIn (AF F) σ J ↔ φ h ∈ HFinIn (AF F) σ J') ∧ ∀ (L : Set (Fin M → E)) h, h ∈ StabFin.SFin σ J L ↔ φ h ∈ StabFin.SFin σ J' L := by sorry

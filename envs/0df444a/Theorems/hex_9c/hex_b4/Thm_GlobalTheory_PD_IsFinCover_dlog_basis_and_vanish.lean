-- Prove2me | Theorems.hex_9c.hex_b4.Thm_GlobalTheory_PD_IsFinCover_dlog_basis_and_vanish
-- name    : GlobalTheory.PD.IsFinCover.dlog_basis_and_vanish
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:51:57.157521+00:00
-- url     : https://prove2.me/theorems/9cb4a0e5-1692-55ed-bb23-00646648d094
-- title:
--   Is Fin Cover: dlog basis and vanish
-- statement:
--   The Is Fin Cover construction uses the dlog basis and vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DlogBasisAndVanishingAboveDimension.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DlogBasisAndVanishingAboveDimension.lean#L9-L30

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_a1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DlogBasisAndVanishingAboveDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
open GlobalTheory GlobalTheory.PD

theorem GlobalTheory.PD.IsFinCover.dlog_basis_and_vanish : ∀ (k : Type) [Field k] [CharZero k] (F K : Type) [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (d : ℕ) (x : Fin (d + 1) → F), IsFinCover k K x → (∃ b : Module.Basis (Fin d) K Ω[K⁄k], ∀ j, b j = (algebraMap F K (x j.succ / x 0))⁻¹ • D k K (algebraMap F K (x j.succ / x 0))) ∧ ∀ q, d < q → ∀ y ∈ ⋀[K]^q Ω[K⁄k], y = 0 := by sorry

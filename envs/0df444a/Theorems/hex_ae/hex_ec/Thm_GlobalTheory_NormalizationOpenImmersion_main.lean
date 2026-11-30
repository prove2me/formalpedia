-- Prove2me | Theorems.hex_ae.hex_ec.Thm_GlobalTheory_NormalizationOpenImmersion_main
-- name    : GlobalTheory.NormalizationOpenImmersion.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:05:38.142735+00:00
-- url     : https://prove2.me/theorems/aeec92de-9731-4049-bc29-ba1e57fb948a
-- title:
--   Normalization Open Immersion: main
-- statement:
--   The Normalization Open Immersion construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionToNormalization.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenImmersionToNormalization.lean#L14-L17

import Mathlib
import Definitions.hex_20.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionToNormalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.NormalizationOpenImmersion

theorem GlobalTheory.NormalizationOpenImmersion.main : ∀ {V P X : AlgebraicGeometry.Scheme.{0}} (c : V ⟶ P) (p : P ⟶ X) [IsSeparated p]
    (j : V ⟶ X) [IsOpenImmersion j] [inst : QuasiCompact c] [inst_1 : QuasiSeparated c]
    (h : c ≫ p = j), IsOpenImmersion c.toNormalization := by sorry

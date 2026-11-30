-- Prove2me | Theorems.hex_b4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_IsChowForm_exists_pderiv_ne_zero_e7adc0d00c55
-- name    : P2M_GroundTheory_Heights__Heights_IsChowForm_exists_pderiv_ne_zero_e7adc0d00c55
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:43:45.549371+00:00
-- url     : https://prove2.me/theorems/b45c2103-06ae-5f05-96b0-e32245a71297
-- title:
--   P2 M Ground Theory Heights  Heights Is Chow Form exists pderiv ne zero e7adc0d00c55: P2 M Ground Theory Heights  Heights Is Chow Form exists pderiv ne zero e7adc0d00c55
-- statement:
--   The P2 M Ground Theory Heights  Heights Is Chow Form exists pderiv ne zero e7adc0d00c55 construction uses the P2 M Ground Theory Heights  Heights Is Chow Form exists pderiv ne zero e7adc0d00c55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowFormBirationalAlgClosed.lean#L35-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PChowFormBirationalAlgClosed.lean#L35-L104

import Mathlib
import Definitions.hex_50.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowFormBirationalAlgClosed
import Definitions.hex_e0.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_RenameProdMapMul
import Definitions.hex_e4.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Assembly
import Definitions.hex_69.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChowFormBirationalAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_IsChowForm_exists_pderiv_ne_zero_e7adc0d00c55 {F : Type} [Field F] [IsAlgClosed F] {p : ℕ} [hp : Fact p.Prime]
    [CharP F p] {n k : ℕ} {P : Ideal (MvPolynomial (Fin n) F)} (hP : IsProjPrime P)
    {g : MvPolynomial (Fin (k + 1) × Fin n) F} (hg : IsChowForm P (k + 1) g) :
    ∃ l, pderiv (0, l) g ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IsChowForm».«exists_pderiv_ne_zero» := P2M_GroundTheory_Heights__Heights_IsChowForm_exists_pderiv_ne_zero_e7adc0d00c55

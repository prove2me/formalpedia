-- Prove2me | Theorems.hex_58.hex_f3.Thm_GlobalTheory_MinorShiftJet_complete_rows
-- name    : GlobalTheory.MinorShiftJet.complete_rows
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:33:06.4062+00:00
-- url     : https://prove2.me/theorems/58f3d00f-3c73-5f4e-9c40-60ee1ecfb43b
-- title:
--   Minor Shift Jet: complete rows
-- statement:
--   The Minor Shift Jet construction uses the complete rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubstSame.lean#L319-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ConstantCoeffSubstSame.lean#L319-L348

import Mathlib
import Definitions.hex_b8.hex_e5.Def_Formalism_LocalToGlobal_CharacterGerms_ContentLargeFromSupplies
import Definitions.hex_9e.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_ContentZeroAt
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_ef.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubstSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds
open GlobalTheory GlobalTheory.MinorShiftJet
variable {k : Type} [CommRing k]
variable {K : Type} [Field K]

theorem GlobalTheory.MinorShiftJet.complete_rows (V : VF K) {n n0 : ℕ} (A : Fin n0 → Fin n → K) (B : Fin n → Fin n0 → K)
    (hA : ∀ c x, V.Ge 0 (A c x)) (hB : ∀ x c, V.Ge 0 (B x c))
    (hAB : ∀ c c', ∑ x, A c x * B x c' = if c = c' then 1 else 0) (j : ℕ) (h0 : n0 ≤ j) (hj : j ≤ n) :
    ∃ (A' : Fin j → Fin n → K) (B' : Fin n → Fin j → K), (∀ c x, V.Ge 0 (A' c x)) ∧
      (∀ x c, V.Ge 0 (B' x c)) ∧ (∀ c c', ∑ x, A' c x * B' x c' = if c = c' then 1 else 0) ∧
      ∀ c, A' (Fin.castLE h0 c) = A c := by sorry

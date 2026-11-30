-- Prove2me | Theorems.hex_d5.hex_a6.Thm_GlobalTheory_NilLie_isInStabilizerNilradicalLie_triple_mul_eq_zero
-- name    : GlobalTheory.NilLie.isInStabilizerNilradicalLie_triple_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:02:30.519306+00:00
-- url     : https://prove2.me/theorems/d5a64952-8d5e-521a-a90e-8e79dcc0394d
-- title:
--   Nil Lie: is In Stabilizer Nilradical Lie triple mul eq zero
-- statement:
--   The Nil Lie construction uses the is In Stabilizer Nilradical Lie triple mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsInStabilizerNilradicalLieTripleMulEqZero.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsInStabilizerNilradicalLieTripleMulEqZero.lean#L87-L91

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiiIff
import Definitions.hex_17.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsInStabilizerNilradicalLieTripleMulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.NilLie
open GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.UG
variable {K : Type} [Field K] {n : ℕ} {s : K →+* K} {J : Matrix (Fin n) (Fin n) K}
  {W : Submodule K (Fin n → K)}

theorem GlobalTheory.NilLie.isInStabilizerNilradicalLie_triple_mul_eq_zero {a b c : Matrix (Fin n) (Fin n) K} (ha : InNil s J W a) (hb : InNil s J W b)
    (hc : InNil s J W c) : a * (b * c) = 0 := by sorry

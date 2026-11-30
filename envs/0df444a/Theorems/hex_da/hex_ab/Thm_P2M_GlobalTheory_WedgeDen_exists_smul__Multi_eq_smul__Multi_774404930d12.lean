-- Prove2me | Theorems.hex_da.hex_ab.Thm_P2M_GlobalTheory_WedgeDen_exists_smul__Multi_eq_smul__Multi_774404930d12
-- name    : P2M_GlobalTheory_WedgeDen_exists_smul__Multi_eq_smul__Multi_774404930d12
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:53:50.623672+00:00
-- url     : https://prove2.me/theorems/daab052b-cacb-5fd8-9fed-c7aaa55d218c
-- title:
--   P2 M Global Theory Wedge Den exists smul  Multi eq smul  Multi 774404930d12: P2 M Global Theory Wedge Den exists smul  Multi eq smul  Multi 774404930d12
-- statement:
--   The P2 M Global Theory Wedge Den exists smul  Multi eq smul  Multi 774404930d12 construction uses the P2 M Global Theory Wedge Den exists smul  Multi eq smul  Multi 774404930d12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorWedgeEqOfLocalizedSpan.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorWedgeEqOfLocalizedSpan.lean#L20-L28

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_ff.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingMapLinearCombination
import Definitions.hex_cc.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorWedgeEqOfLocalizedSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.WedgeDen

theorem P2M_GlobalTheory_WedgeDen_exists_smul__Multi_eq_smul__Multi_774404930d12 : ∀ (R L M : Type) [CommRing R] [Field L] [Algebra R L] [AddCommGroup M] [Module L M] (S : Submonoid R) (n : ℕ) (g w : Fin n → M), (∀ i, ∃ r ∈ S, ∃ c : Fin n → R, algebraMap R L r • w i = ∑ l, algebraMap R L (c l) • g l) → ∃ r ∈ S, ∃ c : R, algebraMap R L r • ExteriorAlgebra.ιMulti L n w = algebraMap R L c • ExteriorAlgebra.ιMulti L n g := by sorry

alias «GlobalTheory».«WedgeDen».«exists_smul_ιMulti_eq_smul_ιMulti» := P2M_GlobalTheory_WedgeDen_exists_smul__Multi_eq_smul__Multi_774404930d12

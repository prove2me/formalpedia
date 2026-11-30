-- Prove2me | Theorems.hex_55.hex_dd.Thm_GlobalTheory_T_restrictScalars_injective_sheaf_acyclic
-- name    : GlobalTheory.T.restrictScalars_injective_sheaf_acyclic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T23:28:25.988249+00:00
-- url     : https://prove2.me/theorems/55dd1f7e-1d19-5c99-a9d2-02b02a23a34d
-- title:
--   T: restrict Scalars injective sheaf acyclic
-- statement:
--   The T construction uses the restrict Scalars injective sheaf acyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictScalarsInjectiveSheafAcyclicStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictScalarsInjectiveSheafAcyclicStatement.lean#L7-L11

import Mathlib
import Definitions.hex_f9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsInjectiveSheafAcyclic
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_50.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictScalarsInjectiveSheafAcyclicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.restrictScalars_injective_sheaf_acyclic : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (I : Shv S) [Injective I] (P : PSh) (n : ℤ), 0 < n → Subsingleton (H R (disc.obj P) ((restr φ).obj I) n) := by sorry

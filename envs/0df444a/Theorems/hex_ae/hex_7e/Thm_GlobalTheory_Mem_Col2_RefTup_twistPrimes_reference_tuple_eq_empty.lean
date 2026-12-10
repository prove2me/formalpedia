-- Prove2me | Theorems.hex_ae.hex_7e.Thm_GlobalTheory_Mem_Col2_RefTup_twistPrimes_reference_tuple_eq_empty
-- name    : GlobalTheory.Mem.Col2.RefTup.twistPrimes_reference_tuple_eq_empty
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:45:40.193892+00:00
-- url     : https://prove2.me/theorems/ae7e824f-e2ee-5002-9169-a7bb43955203
-- title:
--   Ref Tup: twist Primes reference tuple eq empty
-- statement:
--   The Ref Tup construction uses the twist Primes reference tuple eq empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistPrimesReferenceTupleEqEmpty.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwistPrimesReferenceTupleEqEmpty.lean#L23-L27

import Mathlib
import Definitions.hex_fd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneFiniteAdeleDetClassOfIsDetLift
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_14.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPrimesReferenceTupleEqEmpty
import Theorems.hex_e6.hex_b1.Thm_GlobalTheory_Mem_Col2_ColIn_twistPrimes_reference_tuple_eq_empty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.FullDt ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.RefTup

theorem GlobalTheory.Mem.Col2.RefTup.twistPrimes_reference_tuple_eq_empty : ∀ (B : Base) (X : PreX B.toPre) (I : ColIn B X), I.Q I.mu0 = ∅ := by sorry

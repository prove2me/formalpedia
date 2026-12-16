-- Prove2me | Theorems.hex_ce.hex_b2.Thm_GlobalTheory_AtMember_odd_of_mem_levelPrimes
-- name    : GlobalTheory.AtMember.odd_of_mem_levelPrimes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:15:25.431892+00:00
-- url     : https://prove2.me/theorems/ceb21d5d-db4f-580a-831c-4f8a95408229
-- title:
--   At Member: odd of mem level Primes
-- statement:
--   The At Member construction uses the odd of mem level Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IndexBoundCoefficientFieldOfExactSmallField.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IndexBoundCoefficientFieldOfExactSmallField.lean#L21-L24

import Mathlib
import Definitions.hex_d3.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldTies
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LargeFor
import Definitions.hex_60.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOneMemOfIsRayFieldIn
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContainsRayFieldSub
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemOfOrderDvd
import Definitions.hex_48.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFieldDegreeRootDiscrBoundedByRingPolynomialStatement
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeMonotone
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_JointQOfSmallField
import Definitions.hex_02.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayFieldLeAndExistsBase
import Definitions.hex_20.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndexBoundCoefficientFieldOfExactSmallField
import Theorems.hex_bd.hex_34.Thm_GlobalTheory_ColPeriod_levelPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Theta GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.AtMember
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AtMember
open GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.FieldSize

theorem GlobalTheory.AtMember.odd_of_mem_levelPrimes (P : Pre) {p : ℕ} (hp : p ∈ P.host.levelPrimes) : Odd p := by sorry

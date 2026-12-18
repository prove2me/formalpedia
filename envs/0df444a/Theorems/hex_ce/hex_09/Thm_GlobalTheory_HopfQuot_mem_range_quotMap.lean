-- Prove2me | Theorems.hex_ce.hex_09.Thm_GlobalTheory_HopfQuot_mem_range_quotMap
-- name    : GlobalTheory.HopfQuot.mem_range_quotMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:38:43.434046+00:00
-- url     : https://prove2.me/theorems/ce09cdd9-c945-56df-ab59-2ac645f74ea2
-- title:
--   Hopf Quot: mem range quot Map
-- statement:
--   The Hopf Quot construction uses the mem range quot Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotientFiniteCommGroupSchemeClosedSubgrou.lean#L52-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotientFiniteCommGroupSchemeClosedSubgrou.lean#L52-L66

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_af.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankHopfAlgebraEqRangeMulKernelStatement
import Definitions.hex_b6.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveFrobeniusPullbackCotangentModVersc
import Definitions.hex_a4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientFiniteCommGroupSchemeClosedSubgrou
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
noncomputable section
open GlobalTheory GlobalTheory.HopfQuot
variable {k : Type} [Field k] {A : Type} [CommRing A] [HopfAlgebra k A] [IsCocomm k A]
  [Module.Finite k A] {C : Type} [CommRing C] [HopfAlgebra k C] [IsCocomm k C] [Module.Finite k C]
  (π : A →ₐc[k] C)

theorem GlobalTheory.HopfQuot.mem_range_quotMap {a : A} (ha : ∀ x ∈ kerIdeal (CartierDual.map π), x a = 0) :
    a ∈ Set.range (quotMap π) := by sorry

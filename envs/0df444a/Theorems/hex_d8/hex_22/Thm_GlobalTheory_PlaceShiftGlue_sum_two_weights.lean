-- Prove2me | Theorems.hex_d8.hex_22.Thm_GlobalTheory_PlaceShiftGlue_sum_two_weights
-- name    : GlobalTheory.PlaceShiftGlue.sum_two_weights
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:14:25.385474+00:00
-- url     : https://prove2.me/theorems/d822f8ba-ec69-5e05-a79d-293881d1f989
-- title:
--   Place Shift Glue: sum two weights
-- statement:
--   The Place Shift Glue construction uses the sum two weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaceShiftOfDieudonne.lean#L49-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaceShiftOfDieudonne.lean#L49-L63

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_82.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PlaceShiftSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_49.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicity
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsDvrCardEqFinrank
import Definitions.hex_5e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepBasisCharpoly
import Definitions.hex_a6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsomComp
import Definitions.hex_65.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrEmbeddingDeterminantValueStatement
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaximalIdealIffNormLt
import Definitions.hex_f7.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentQuotientDatumCompatStatement
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse
import Definitions.hex_ef.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieNumberFieldPointStatement
import Definitions.hex_8d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichLatticeRepStatement
import Definitions.hex_b3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichOfPrismaticDieudonneStatement
import Definitions.hex_e7.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieHodgeTateKernelStatement
import Definitions.hex_d8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichStarRepStatement
import Definitions.hex_a9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceShiftOfDieudonne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
open GlobalTheory GlobalTheory.PlaceShiftGlue
open Classical

theorem GlobalTheory.PlaceShiftGlue.sum_two_weights {ι : Type} [Finite ι] (S : ι → Prop) (n : ι → ℕ) (κ : ι → ℝ) (κ₀ : ℝ) (a q : ℕ)
    (hn : ∀ i, n i = if S i then a else q) :
    ((a + q : ℕ) : ℝ) * κ₀ + ∑ᶠ i, (n i : ℝ) * κ i =
      a * (κ₀ + ∑ᶠ i, if S i then κ i else 0) + q * (κ₀ + ∑ᶠ i, if S i then 0 else κ i) := by sorry

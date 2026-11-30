-- Prove2me | Theorems.hex_51.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_StepIdeal_mem_ker_stepCoord
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.StepIdeal.mem_ker_stepCoord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:08:34.288274+00:00
-- url     : https://prove2.me/theorems/51c2614b-9c07-50dd-9e94-d91bae338381
-- title:
--   Step Ideal: mem ker step Coord
-- statement:
--   The Step Ideal construction uses the mem ker step Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CharacterLatticeFibreIdealLocallyFree.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CharacterLatticeFibreIdealLocallyFree.lean#L34-L43

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SmulMemSpanOver
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_a5.hex_de.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeBaseChangeSummandStatement
import Definitions.hex_cb.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeSummandCriterionStatement
import Definitions.hex_b8.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeFibreIdealLocallyFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.StepIdeal
open GlobalTheory.CompanionTheory.Ar.Num
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.StepIdeal.mem_ker_stepCoord {n : ℕ} (i : Fin n) (v : annSub Ω n i) :
    v ∈ LinearMap.ker (stepCoord Ω i) ↔ (v : Fin n → Ω) ∈ annSub Ω n ((i : ℕ) + 1) := by sorry

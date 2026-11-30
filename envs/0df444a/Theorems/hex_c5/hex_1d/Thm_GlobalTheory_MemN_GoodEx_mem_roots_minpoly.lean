-- Prove2me | Theorems.hex_c5.hex_1d.Thm_GlobalTheory_MemN_GoodEx_mem_roots_minpoly
-- name    : GlobalTheory.MemN.GoodEx.mem_roots_minpoly
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T06:31:17.081255+00:00
-- url     : https://prove2.me/theorems/c51d7ad2-0bed-40a7-bd2e-f0bd7eb0c3b9
-- title:
--   Good Ex: mem roots minpoly
-- statement:
--   The Good Ex construction uses the mem roots minpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L177-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L177-L182

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.CyclotomicNorms
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.GoodEx
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.MemN.GoodEx.mem_roots_minpoly {x y : Fbar g} (h : y ∈ rootsBar (minpoly (ZMod g) x)) :
    ∃ i, i < (minpoly (ZMod g) x).natDegree ∧ y = x ^ g ^ i := by sorry

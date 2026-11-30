-- Prove2me | Theorems.hex_59.hex_58.Thm_GlobalTheory_MemN_GoodEx_Gen_cross
-- name    : GlobalTheory.MemN.GoodEx.Gen.cross
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:50:52.697352+00:00
-- url     : https://prove2.me/theorems/59587e07-7952-5ca1-9b1f-259ca52a8b29
-- title:
--   Gen: cross
-- statement:
--   The Gen construction uses the cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L294-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L294-L303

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

theorem GlobalTheory.MemN.GoodEx.Gen.cross {d e : ℕ} {T : Finset (ZMod g)ˣ} {x x' y z : Fbar g} (h : Gen d T x) (h' : Gen e T x') (he0 : 0 < e)
    (hed : e < d) {l : ℕ} (hl : l.Prime) (hn : ¬ Exc g d l) (hy : y ∈ rootsBar (minpoly (ZMod g) x))
    (hz : z ∈ rootsBar (minpoly (ZMod g) x')) : primeToPart l y ≠ primeToPart l z := by sorry

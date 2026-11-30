-- Prove2me | Theorems.hex_7f.hex_28.Thm_GlobalTheory_FockMinorExtremal_der_plus
-- name    : GlobalTheory.FockMinorExtremal.der_plus
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:29:07.751561+00:00
-- url     : https://prove2.me/theorems/7f286f7e-47d6-5a6f-9396-68c5b9ae2123
-- title:
--   Fock Minor Extremal: der plus
-- statement:
--   The Fock Minor Extremal construction uses the der plus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HarmonicMinorProductDeltaExtremalFirstMember.lean#L129-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HarmonicMinorProductDeltaExtremalFirstMember.lean#L129-L136

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_b8.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FockSingularValues
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Definitions.hex_b1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HarmonicMinorProductDeltaExtremalFirstMember
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FockMinorExtremal
open MvPolynomial GlobalTheory.JointHarm GlobalTheory.JointHarm.Minor GlobalTheory.Capelli
variable {p q n : ℕ}

theorem GlobalTheory.FockMinorExtremal.der_plus (hn : p + q < n) (ap : Fin p → ℕ) (am : Fin q → ℕ) (hp : Antitone ap) {i j : Fin p}
    (hij : i ≤ j) :
    rowDer (vPlus p q n) i j (delta hn ap am) = (if i = j then (ap i : ℂ) else 0) • delta hn ap am := by sorry

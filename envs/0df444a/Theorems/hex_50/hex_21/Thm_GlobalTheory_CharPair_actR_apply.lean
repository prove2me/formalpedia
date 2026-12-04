-- Prove2me | Theorems.hex_50.hex_21.Thm_GlobalTheory_CharPair_actR_apply
-- name    : GlobalTheory.CharPair.actR_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:03:59.748912+00:00
-- url     : https://prove2.me/theorems/502140b3-a993-531b-b3bb-92e28d35c3a3
-- title:
--   Char Pair: act R apply
-- statement:
--   The Char Pair construction uses the act R apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetSNeZero.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetSNeZero.lean#L59-L60

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_60.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBilinearFischerPairingMatrixEntryPolynomia
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.CharPair
variable (P Q R S : ℕ)
variable {P Q}
variable (P Q)

theorem GlobalTheory.CharPair.actR_apply (k : ℕ) (Z : Mat P Q) : actR P Q R k Z = ∑ i, ∑ j, Z i j • opR P Q R k i j := by sorry

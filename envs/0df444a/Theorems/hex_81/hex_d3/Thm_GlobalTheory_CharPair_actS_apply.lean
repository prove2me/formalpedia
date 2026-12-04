-- Prove2me | Theorems.hex_81.hex_d3.Thm_GlobalTheory_CharPair_actS_apply
-- name    : GlobalTheory.CharPair.actS_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:45:27.18744+00:00
-- url     : https://prove2.me/theorems/81d37e4c-1129-5a2b-aa0e-86b689bf4d33
-- title:
--   Char Pair: act S apply
-- statement:
--   The Char Pair construction uses the act S apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetSNeZero.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetSNeZero.lean#L62-L63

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

theorem GlobalTheory.CharPair.actS_apply (k' : ℕ) (Z : Mat P Q) : actS P Q S k' Z = ∑ i, ∑ j, Z i j • opS P Q S k' i j := by sorry

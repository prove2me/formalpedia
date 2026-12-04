-- Prove2me | Theorems.hex_97.hex_09.Thm_GlobalTheory_CharPair_L_detS
-- name    : GlobalTheory.CharPair.L_detS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:39:31.224904+00:00
-- url     : https://prove2.me/theorems/97091fe5-3d86-51c5-95b9-0aa23076c17e
-- title:
--   Char Pair: L det S
-- statement:
--   The Char Pair construction uses the L det S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormExists.lean#L56-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormExists.lean#L56-L56

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_60.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBilinearFischerPairingMatrixEntryPolynomia
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_28.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockInvariantSubspaceEquivariantProjectionStatement
import Definitions.hex_dd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousComponentInRangeEmbeddingStatement
import Definitions.hex_75.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveRankEmbeddingStatement
import Definitions.hex_7c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionCommutesWithEmbeddingStatement
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionLowerLeftCommutesEmbeddingStatement
import Definitions.hex_d6.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionUpperLeftCommutesEmbeddingStatement
import Definitions.hex_50.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionLowerRightCommutesEmbeddingStatement
import Definitions.hex_20.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedUpperStatement
import Definitions.hex_60.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedLowerStatement
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointUpperBlockStatement
import Definitions.hex_76.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointLowerBlockStatement
import Definitions.hex_fa.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasFormStatement
import Definitions.hex_18.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open GlobalTheory GlobalTheory.CharPair

theorem GlobalTheory.CharPair.L_detS (P Q S : ℕ) (h : Q ≤ S) : detS P Q S h ≠ 0 := by sorry

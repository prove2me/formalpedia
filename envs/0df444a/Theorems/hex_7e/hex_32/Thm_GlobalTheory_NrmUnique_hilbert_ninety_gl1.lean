-- Prove2me | Theorems.hex_7e.hex_32.Thm_GlobalTheory_NrmUnique_hilbert_ninety_gl1
-- name    : GlobalTheory.NrmUnique.hilbert_ninety_gl1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:29:42.176986+00:00
-- url     : https://prove2.me/theorems/7e32ed10-3156-5924-a5be-2357544f041b
-- title:
--   Nrm Unique: hilbert ninety gl1
-- statement:
--   The Nrm Unique construction uses the hilbert ninety gl1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjOfTwistedNormConjHermitianTripleRegul.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjOfTwistedNormConjHermitianTripleRegul.lean#L23-L23

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_eb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
import Definitions.hex_8d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Hilbert90TensorPadicUnramifiedExtensionStatement
import Definitions.hex_c8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormConjNormalizeAndDegreeOneStatement
import Definitions.hex_1e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormProductIterateTwistedConjStatement
import Definitions.hex_79.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTripleFrobeniusTwistOrderFixedPointsStatement
import Definitions.hex_b9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixAdjoinTensorUnramifiedOfCommuteSeparStatement
import Definitions.hex_82.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixAdjoinTensorUnramifiedToMatrixInjectiveStatement
import Definitions.hex_4b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjOfTwistedNormEqGLOneUnramifiedStatement
import Definitions.hex_7c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjOfTwistedNormConjHermitianTripleRegul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.NrmUnique

theorem GlobalTheory.NrmUnique.hilbert_ninety_gl1 : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), 0 < r → ∀ δ δ' : GL (Fin 1) (Qr p r), nrmG (GlobalTheory.LKLoc.sig p (Q0 p) 1 r) r δ = nrmG (GlobalTheory.LKLoc.sig p (Q0 p) 1 r) r δ' → ∃ h : GL (Fin 1) (Qr p r), δ' = h⁻¹ * δ * GlobalTheory.LKLoc.sig p (Q0 p) 1 r h := by sorry

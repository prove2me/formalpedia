-- Prove2me | Theorems.hex_67.hex_81.Thm_GlobalTheory_NrmUnique_twConj_place
-- name    : GlobalTheory.NrmUnique.twConj_place
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:29:42.929358+00:00
-- url     : https://prove2.me/theorems/67815dfd-727d-5bf6-8e55-12954fa1be13
-- title:
--   Nrm Unique: tw Conj place
-- statement:
--   The Nrm Unique construction uses the tw Conj place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjOfTwistedNormConjHermitianTripleRegul.lean#L52-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedConjOfTwistedNormConjHermitianTripleRegul.lean#L52-L89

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
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem GlobalTheory.NrmUnique.twConj_place (p : ℕ) [Fact p.Prime] (r : ℕ) (hr : 0 < r) (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] (n : ℕ) (γ : GL (Fin n) K) (hγ : γ.val.charpoly.Separable)
    (δ δ' : GL (Fin n) (KQ p K r))
    (hc : Commute δ.val (γ.val.map (inclK p K r))) (hc' : Commute δ'.val (γ.val.map (inclK p K r)))
    (hN : nrmG (sigRes p K n r) r δ = nrmG (sigRes p K n r) r δ') :
    ∃ h : GL (Fin n) (KQ p K r), δ' = h⁻¹ * δ * sigRes p K n r h ∧
      ∀ y : GL (Fin n) K, Commute y.val γ.val → Commute h.val (y.val.map (inclK p K r)) := by sorry

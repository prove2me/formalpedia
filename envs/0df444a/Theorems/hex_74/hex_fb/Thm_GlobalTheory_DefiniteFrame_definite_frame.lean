-- Prove2me | Theorems.hex_74.hex_fb.Thm_GlobalTheory_DefiniteFrame_definite_frame
-- name    : GlobalTheory.DefiniteFrame.definite_frame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:46:11.001608+00:00
-- url     : https://prove2.me/theorems/74fbcfa1-7aa5-5b3a-b826-32b1d49c87ac
-- title:
--   Definite Frame: definite frame
-- statement:
--   The Definite Frame construction uses the definite frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteHermitianEqPmGramUnitaryCompact.lean#L65-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteHermitianEqPmGramUnitaryCompact.lean#L65-L98

import Mathlib
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRep
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_bd.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteHermitianEqPmGramUnitaryCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.DefiniteFrame

theorem GlobalTheory.DefiniteFrame.definite_frame (n p q : ℕ) (J : Matrix (Fin n) (Fin n) ℂ)
    (h : Formalism.UG.HasSignature J p q) (hpq : p = 0 ∨ q = 0) :
    (∃ B : Matrix (Fin n) (Fin n) ℂ, IsUnit B.det ∧ (J = Bᴴ * B ∨ J = -(Bᴴ * B))) ∧
      IsCompact (Formalism.QuantumDeterminants.UH J) := by sorry

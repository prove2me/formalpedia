-- Prove2me | Theorems.hex_bf.hex_86.Thm_GlobalTheory_BasesFin_trForm_denom
-- name    : GlobalTheory.BasesFin.trForm_denom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:56:57.32838+00:00
-- url     : https://prove2.me/theorems/bf861bca-ffbf-5a4f-bd9d-113cdd2f0976
-- title:
--   Bases Fin: tr Form denom
-- statement:
--   The Bases Fin construction uses the tr Form denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralVectorBasesBoundedFiniteUnitaryClasses.lean#L11-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralVectorBasesBoundedFiniteUnitaryClasses.lean#L11-L44

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_cf.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralMatrixRelatingIntegralVectorZBasesStatement
import Definitions.hex_ce.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryOfPreservesHermitianTraceFormIntegralBasiStatement
import Definitions.hex_47.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralVectorBasesBoundedFiniteUnitaryClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
open GlobalTheory GlobalTheory.BasesFin

theorem GlobalTheory.BasesFin.trForm_denom : ∀ (I : AutInst), ∃ c : ℕ, 0 < c ∧ ∀ x y : Fin I.n → I.E, IntVec I x → IntVec I y →
    ∃ m : ℤ, (c : ℚ) * trForm I x y = m := by sorry

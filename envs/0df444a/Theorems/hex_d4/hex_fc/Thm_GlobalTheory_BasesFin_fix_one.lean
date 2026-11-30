-- Prove2me | Theorems.hex_d4.hex_fc.Thm_GlobalTheory_BasesFin_fix_one
-- name    : GlobalTheory.BasesFin.fix_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:56:59.808312+00:00
-- url     : https://prove2.me/theorems/d4fcc714-f8db-5ba9-9c14-95f962844b7b
-- title:
--   Bases Fin: fix one
-- statement:
--   The Bases Fin construction uses the fix one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralVectorBasesBoundedFiniteUnitaryClasses.lean#L46-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralVectorBasesBoundedFiniteUnitaryClasses.lean#L46-L62

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_cf.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralMatrixRelatingIntegralVectorZBasesStatement
import Definitions.hex_ce.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryOfPreservesHermitianTraceFormIntegralBasiStatement
import Definitions.hex_47.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralVectorBasesBoundedFiniteUnitaryClasses
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem GlobalTheory.BasesFin.fix_one (I : AutInst) {N : ℕ} (e : Fin N → Fin I.n → I.E) (A : Matrix (Fin I.n) (Fin I.n) I.E)
    (he : IsZBasis I e) (hA : ∀ j, A *ᵥ e j = e j) : A = 1 := by sorry

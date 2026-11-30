-- Prove2me | Theorems.hex_88.hex_9d.Thm_GlobalTheory_Mem_ColsModel_T_win
-- name    : GlobalTheory.Mem.ColsModel.T_win
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:03:57.229922+00:00
-- url     : https://prove2.me/theorems/889d486a-47c7-584e-881d-571e3aba5cf1
-- title:
--   Cols Model: T win
-- statement:
--   The Cols Model construction uses the T win property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsPotential.lean#L215-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsPotential.lean#L215-L219

import Mathlib
import Definitions.hex_c6.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_4a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralDetOfPreservesLattice
import Definitions.hex_77.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPotential
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ColsModel
open Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory.MemberTorsor
variable (B : Pre)

theorem GlobalTheory.Mem.ColsModel.T_win (C : Cols0 B) (u : B.Word) : (C.mem u).A.Tstar ≤ ((C.mem u).A.T : ℝ) ∧
    ((C.mem u).A.T : ℝ) ≤ (1 + 1 / ((B.R.f : ℝ) * B.R.k)) * (C.mem u).A.Tstar := by sorry

-- Prove2me | Theorems.hex_a0.hex_40.Thm_GlobalTheory_T_admissible_parabolic_induction
-- name    : GlobalTheory.T.admissible_parabolic_induction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:40:39.166316+00:00
-- url     : https://prove2.me/theorems/a04008cd-2e29-5d29-8749-d3ad0b12eaf8
-- title:
--   T: admissible parabolic induction
-- statement:
--   The T construction uses the admissible parabolic induction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleParabolicInductionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdmissibleParabolicInductionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2a.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleParabolicInduction
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8c.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_IrrAdm
import Definitions.hex_87.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_AdmProd
import Definitions.hex_ae.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleParabolicInductionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.admissible_parabolic_induction : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {c n : ℕ} (N : Fin c → ℕ) (h : ∑ i, N i = n) (σ : ∀ i, GlobalTheory.CuspRep.SmIrr (GL (Fin (N i)) k)), GlobalTheory.PRep.IsAdmissible (GlobalTheory.SmGL.multiProd (GlobalTheory.SmGL.stdBlocks N h) fun i => (σ i).ρ) := by sorry

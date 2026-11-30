-- Prove2me | Theorems.hex_9d.hex_1c.Thm_PositivityTheory_PfBern_Props2_finite_orbit_of_isSmooth
-- name    : PositivityTheory.PfBern.Props2.finite_orbit_of_isSmooth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:04:54.766188+00:00
-- url     : https://prove2.me/theorems/9d1c30fc-8f36-56c9-8949-f40b2ffa31a3
-- title:
--   Props2: finite orbit of is Smooth
-- statement:
--   The Props2 construction uses the finite orbit of is Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/UnitaryAdmissibleComplements/UnitaryAdmissibleComplementHolds.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/UnitaryAdmissibleComplements/UnitaryAdmissibleComplementHolds.lean#L16-L27

import Mathlib
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Definitions.hex_0e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSubrepFixedOfUnitary
import Definitions.hex_66.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenSubgroupsBasis
import Definitions.hex_95.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_UnitaryAdmissibleComplementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Props2
variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup X] [Module ℂ X]

theorem PositivityTheory.PfBern.Props2.finite_orbit_of_isSmooth {ρ : Representation ℂ G X} (hρ : IsSmooth ρ) (K : Subgroup G)
    (hK : IsCompact (K : Set G)) (w : X) : (Set.range fun k : K => ρ k w).Finite := by sorry

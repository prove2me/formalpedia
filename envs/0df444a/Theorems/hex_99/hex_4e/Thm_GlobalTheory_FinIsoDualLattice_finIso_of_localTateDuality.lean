-- Prove2me | Theorems.hex_99.hex_4e.Thm_GlobalTheory_FinIsoDualLattice_finIso_of_localTateDuality
-- name    : GlobalTheory.FinIsoDualLattice.finIso_of_localTateDuality
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:01.008807+00:00
-- url     : https://prove2.me/theorems/994e7e3c-8f09-4fff-adf0-80bf2f773492
-- title:
--   Fin Iso Dual Lattice: fin Iso of local Tate Duality
-- statement:
--   The Fin Iso Dual Lattice construction uses the fin Iso of local Tate Duality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinIsoDualLatticeOfLocalTateDuality.lean#L14-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FinIsoDualLatticeOfLocalTateDuality.lean#L14-L47

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_1a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientOfCompleteNakayama
import Definitions.hex_6b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeModuleAdicCompleteSeparated
import Definitions.hex_ad.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactDvrAdicCompleteSeparatedUniformizerStatement
import Definitions.hex_8a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatFiniteFreeStatement
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFreeModuleCompactAdicDvrStatement
import Definitions.hex_a8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleEqAddUniformizerSmulAddCoboundaryStatement
import Definitions.hex_b9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModUniformiserCocyclesFiniteClassesLocalStatement
import Definitions.hex_2b.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinIsoDualLatticeOfLocalTateDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.Gal ReciprocityTheory.ChartRestriction.T2
open GlobalTheory GlobalTheory.FinIsoDualLattice

theorem GlobalTheory.FinIsoDualLattice.finIso_of_localTateDuality (hT : Formalism.GaloisCohomology.LocalTateDualityK) : FinIso := by sorry

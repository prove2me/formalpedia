-- Prove2me | Theorems.hex_76.hex_1f.Thm_GlobalTheory_BK_Hom_map_frob_smul_one
-- name    : GlobalTheory.BK.Hom.map_frob_smul_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:19:02.47684+00:00
-- url     : https://prove2.me/theorems/761ffa43-056f-59f8-91d4-d87e88b37484
-- title:
--   Hom: map frob smul one
-- statement:
--   The Hom construction uses the map frob smul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobMemLeftDivisorSetPhiModuleHom.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobMemLeftDivisorSetPhiModuleHom.lean#L75-L79

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BddOfMemLdivSet
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobMemLeftDivisorSetPhiModuleHom
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Hom
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]

theorem GlobalTheory.BK.Hom.map_frob_smul_one (l : ℕ) [Fact l.Prime] {μ : Type} [DecidableEq μ] (h : K⟦X⟧) :
    (h • (1 : Matrix μ μ K⟦X⟧)).map (frob K l) = frob K l h • (1 : Matrix μ μ K⟦X⟧) := by sorry

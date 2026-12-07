-- Prove2me | Theorems.hex_c9.hex_ff.Thm_GlobalTheory_BSP_map_smul_ringHom
-- name    : GlobalTheory.BSP.map_smul_ringHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:55:48.483527+00:00
-- url     : https://prove2.me/theorems/c9ffc83a-8d15-5856-94fd-117ec8b983bb
-- title:
--   BSP: map smul ring Hom
-- statement:
--   The BSP construction uses the map smul ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeBasisFrobeniusEquationDisc.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LatticeBasisFrobeniusEquationDisc.lean#L51-L53

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_fc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Imports
import Definitions.hex_0c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitClosedDiscFrobeniusEisensteinStatement
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TopBasisDiscRegularStatement
import Definitions.hex_d1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPeriodMemNonZeroDivisorsDiscStatement
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_f0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeBasisFrobeniusEquationDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.map_smul_ringHom {R R' : Type} [CommRing R] [CommRing R'] {m n : Type} (f : R →+* R') (c : R)
    (M : Matrix m n R) : (c • M).map f = f c • M.map f := by sorry

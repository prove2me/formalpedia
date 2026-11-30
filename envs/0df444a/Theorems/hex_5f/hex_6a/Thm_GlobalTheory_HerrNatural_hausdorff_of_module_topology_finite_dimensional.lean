-- Prove2me | Theorems.hex_5f.hex_6a.Thm_GlobalTheory_HerrNatural_hausdorff_of_module_topology_finite_dimensional
-- name    : GlobalTheory.HerrNatural.hausdorff_of_module_topology_finite_dimensional
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:28:36.262858+00:00
-- url     : https://prove2.me/theorems/5f6a1bee-b6a0-4092-a4cc-8aea32d99b38
-- title:
--   Herr Natural: hausdorff of module topology finite dimensional
-- statement:
--   The Herr Natural construction uses the hausdorff of module topology finite dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HausdorffOfModuleTopologyFiniteDimensional.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HausdorffOfModuleTopologyFiniteDimensional.lean#L15-L20

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HausdorffOfModuleTopologyFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrNatural
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct

theorem GlobalTheory.HerrNatural.hausdorff_of_module_topology_finite_dimensional (L V : Type) [Field L] [TopologicalSpace L] [IsTopologicalRing L]
    [T2Space L] [AddCommGroup V] [Module L V] [TopologicalSpace V] [IsModuleTopology L V]
    [FiniteDimensional L V] : T2Space V := by sorry

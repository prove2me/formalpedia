-- Prove2me | Theorems.hex_9d.hex_a2.Thm_GlobalTheory_BSP_Res_sol_mem_range
-- name    : GlobalTheory.BSP.Res.sol_mem_range
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T23:27:10.716099+00:00
-- url     : https://prove2.me/theorems/9da27ae0-6be9-564c-81aa-056e1745d195
-- title:
--   Res: sol mem range
-- statement:
--   The Res construction uses the sol mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWittResidueFieldInRingOfIntegers.lean#L30-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWittResidueFieldInRingOfIntegers.lean#L30-L55

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_86.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittResidueFieldInRingOfIntegers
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.Res
open IsLocalRing

theorem GlobalTheory.BSP.Res.sol_mem_range {O F : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    [Fintype (ResidueField O)] [Field F] (f : O →+* F) (hf : Function.Injective f) (y : F)
    (hy : y ^ Fintype.card (ResidueField O) = y) : ∃ t, f t = y := by sorry

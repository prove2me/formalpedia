-- Prove2me | Theorems.hex_65.hex_fd.Thm_GlobalTheory_BdRLatticeGens_isUnit_aDp_zA
-- name    : GlobalTheory.BdRLatticeGens.isUnit_aDp_zA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:56:06.955023+00:00
-- url     : https://prove2.me/theorems/65fdb5cb-a949-5090-b063-f0d6fa392190
-- title:
--   Bd RLattice Gens: is Unit a Dp z A
-- statement:
--   The Bd RLattice Gens construction uses the is Unit a Dp z A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBdRPlusLatticeGeneratorsDdR.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBdRPlusLatticeGeneratorsDdR.lean#L54-L56

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BdRFiltrationKerThetaGeneratorFactsStatement
import Definitions.hex_50.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBdRPlusLatticeGeneratorsDdR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BdRLatticeGens
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.BdRLatticeGens.isUnit_aDp_zA {y : ℤ_[l]} (hy : y ≠ 0) : IsUnit (aDp l (Per.zA l y)) := by sorry

-- Prove2me | Theorems.hex_b5.hex_e0.Thm_GlobalTheory_Cyc_Decomp_Coord_inC_zero
-- name    : GlobalTheory.Cyc.Decomp.Coord.inC_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:25:57.217198+00:00
-- url     : https://prove2.me/theorems/b5e0b127-e966-551e-b52d-01412cce61af
-- title:
--   Coord: in C zero
-- statement:
--   The Coord construction uses the in C zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OcTensorCoeffBasisCoordsMemCyclotomicLevelOfPowe.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OcTensorCoeffBasisCoordsMemCyclotomicLevelOfPowe.lean#L17-L18

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeAlgebraMapOC
import Definitions.hex_b0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDecompositionCompletedCyclotomicIntegers
import Definitions.hex_56.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OcTensorCoeffBasisCoordsMemCyclotomicLevelOfPowe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Decomp GlobalTheory.Cyc.Decomp.Coord
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.Decomp TensorProduct
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Cyc.Decomp.Coord.inC_zero (F : IntermediateField ℚ_[l] (Om l)) : (0 : PadicComplex l) ∈ inC F := by sorry

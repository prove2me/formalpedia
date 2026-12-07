-- Prove2me | Theorems.hex_97.hex_5c.Thm_GlobalTheory_PMon_FLOne_det_mem_one
-- name    : GlobalTheory.PMon.FLOne.det_mem_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:52:31.875747+00:00
-- url     : https://prove2.me/theorems/975c9056-441f-58fc-97a8-a1394fe682eb
-- title:
--   FLOne: det mem one
-- statement:
--   The FLOne construction uses the det mem one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FundamentalLemmaLatticeDegreeOne.lean#L60-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FundamentalLemmaLatticeDegreeOne.lean#L60-L72

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_b3.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantEqUnramifiedMulPeriodStatement
import Definitions.hex_05.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndependentFrobSolutionsCrisProofStatement
import Definitions.hex_77.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecondKindMatrixMooreDetNeZeroStatement
import Definitions.hex_18.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantCrisPlusNeZeroStatement
import Definitions.hex_b6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisPlusFrobeniusStableSubringInFilZeroStatement
import Definitions.hex_82.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalLemmaLatticeDegreeOne
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.FLOne
open Matrix
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.PMon.FLOne.det_mem_one {AI : LocAinf l P} (T : LocTied l P AI) (M : Matrix n n P.R.BdR) (v : n → P.R.BdR)
    (hM : ∀ i j, M i j ∈ Fil P 0) (hv : ∀ j, v j ∈ Fil P 0) (k : n) (hk : v k ∉ Fil P 1)
    (h : ∀ i, (M *ᵥ v) i ∈ Fil P 1) : M.det ∈ Fil P 1 := by sorry

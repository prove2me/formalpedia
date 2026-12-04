-- Prove2me | Theorems.hex_51.hex_62.Thm_GlobalTheory_PMon_Model_no_neg
-- name    : GlobalTheory.PMon.Model.no_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:24:43.712607+00:00
-- url     : https://prove2.me/theorems/516250ca-05f6-5aff-ac99-036a75c9b283
-- title:
--   Model: no neg
-- statement:
--   The Model construction uses the no neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/PotentiallySemistableCyclotomicSum.lean#L178-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/PotentiallySemistableCyclotomicSum.lean#L178-L194

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_99.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PotentiallySemistableCyclotomicSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Model
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.PMon.Model.no_neg (K : FinExt l) (u : P.R.BdRˣ) (hu : (u : P.R.BdR) ∈ Fil P 0) (d : ℕ)
    (h : ∀ g : ↥(GK K), algebraMap ℚ_[l] P.R.BdR ((P.χQ (g : GQ l) ^ ((d + 1 : ℕ) : ℤ) : ℚ_[l]ˣ) : ℚ_[l]) *
      P.actQdR (g : GQ l) u = u) : False := by sorry

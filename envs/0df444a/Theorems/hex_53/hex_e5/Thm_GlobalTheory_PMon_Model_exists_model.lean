-- Prove2me | Theorems.hex_53.hex_e5.Thm_GlobalTheory_PMon_Model_exists_model
-- name    : GlobalTheory.PMon.Model.exists_model
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:36.578623+00:00
-- url     : https://prove2.me/theorems/53e5bb3b-cf81-59a9-bb68-1350b873ce43
-- title:
--   Model: exists model
-- statement:
--   The Model construction uses the exists model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/PotentiallySemistableCyclotomicSum.lean#L312-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/PotentiallySemistableCyclotomicSum.lean#L312-L319

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_99.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PotentiallySemistableCyclotomicSum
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

theorem GlobalTheory.PMon.Model.exists_model (l : ℕ) [Fact l.Prime] {r : ℕ} (hr : 0 < r) :
    ∃ (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) ∧
    ∃ (K : FinExt l) (ρ : ↥(GK K) →* GL (Fin 1) ↥(MaximalUnramifiedExtension l)), ρ ≠ 1 ∧ IsRat r ρ ∧ AdmDR P ρ ∧ AdmSt P ρ ∧
      Framed P ρ (fun (_ : Fin r) _ => 1) ∧ ¬ Splits r ρ := by sorry

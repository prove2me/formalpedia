-- Prove2me | Theorems.hex_c6.hex_bb.Thm_GlobalTheory_PMon_Model_kummer_period
-- name    : GlobalTheory.PMon.Model.kummer_period
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:59.793078+00:00
-- url     : https://prove2.me/theorems/c6bb9036-782f-5ff5-b599-e1d15e6ae66d
-- title:
--   Model: kummer period
-- statement:
--   The Model construction uses the kummer period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/PotentiallySemistableCyclotomicSum.lean#L282-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/PotentiallySemistableCyclotomicSum.lean#L282-L307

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

theorem GlobalTheory.PMon.Model.kummer_period (g : GQ l) :
    !![ks P (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) (P.χQ g : ℚ_[l])), ks P (algebraMap ℚ_[l] ↥(MaximalUnramifiedExtension l) (kummer P g : ℚ_[l])); 0, 1] *
      (!![Polynomial.C ((tU P ^ (-1 : ℤ) : P.R.Bˣ) : P.R.B),
        -(Polynomial.C ((tU P ^ (-1 : ℤ) : P.R.Bˣ) : P.R.B) * Polynomial.X); 0, 1] : Matrix (Fin 2) (Fin 2) (Bst P)).map
        (actSt P g) =
      !![Polynomial.C ((tU P ^ (-1 : ℤ) : P.R.Bˣ) : P.R.B),
        -(Polynomial.C ((tU P ^ (-1 : ℤ) : P.R.Bˣ) : P.R.B) * Polynomial.X); 0, 1] := by sorry

-- Prove2me | Theorems.hex_6e.hex_9e.Thm_GlobalTheory_PMon_isSst_of_periodMatrix
-- name    : GlobalTheory.PMon.isSst_of_periodMatrix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:03:55.992428+00:00
-- url     : https://prove2.me/theorems/6e9e54fd-386e-515e-8f9a-d39a4afe51de
-- title:
--   PMon: is Sst of period Matrix
-- statement:
--   The PMon construction uses the is Sst of period Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSemistableOfInvertiblePeriodMatrixSemistableRi.lean#L12-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSemistableOfInvertiblePeriodMatrixSemistableRi.lean#L12-L109

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_3e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistablePeriodRingGaloisInvariantsIffConstStatement
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_a0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemistableOfInvertiblePeriodMatrixSemistableRi
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon
open Matrix

theorem GlobalTheory.PMon.isSst_of_periodMatrix : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (n : Type) [Fintype n] [DecidableEq n] (K : FinExt l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V]
    (b : Module.Basis n ℚ_[l] V) (ρ : Representation ℚ_[l] ↥(GK K) V) (Q : GL n (Bst P)),
    (∀ g : ↥(GK K), (LinearMap.toMatrix b b (ρ g)).map (algebraMap ℚ_[l] (Bst P)) *
      (Q : Matrix n n (Bst P)).map (actSt P (g : GQ l)) = Q) → IsSst P ρ := by sorry

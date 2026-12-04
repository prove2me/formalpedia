-- Prove2me | Theorems.hex_a3.hex_2c.Thm_GlobalTheory_BKLim_isCrys_of_bcris_matrix
-- name    : GlobalTheory.BKLim.isCrys_of_bcris_matrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:28:58.821563+00:00
-- url     : https://prove2.me/theorems/a32c0aa0-a380-593d-b927-054076254bcd
-- title:
--   BKLim: is Crys of bcris matrix
-- statement:
--   The BKLim construction uses the is Crys of bcris matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCrystallineOfInvariantUnitBcrisMatrix.lean#L14-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCrystallineOfInvariantUnitBcrisMatrix.lean#L14-L79

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_06.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankInvariantsEqOfInvertiblePeriodMatrix
import Definitions.hex_25.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorProductBasisCoordinates
import Definitions.hex_29.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineOfInvariantUnitBcrisMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BKLim

theorem GlobalTheory.BKLim.isCrys_of_bcris_matrix : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (d : ℕ) (ρ : ↥(GK K) →* GL (Fin d) ℤ_[l]) (U : Matrix (Fin d) (Fin d) (Per.Bcris l)), IsUnit U → (∀ g : ↥(GK K), (ρ g).val.map (Per.zB l) * U.map (Per.σB (g : GQ l)) = U) → IsCrys (P.PD K) (qRep ρ) := by sorry

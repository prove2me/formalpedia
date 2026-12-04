-- Prove2me | Theorems.hex_88.hex_6b.Thm_GlobalTheory_UnrPer_pow_dvd_of_lift
-- name    : GlobalTheory.UnrPer.pow_dvd_of_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:00:11.110089+00:00
-- url     : https://prove2.me/theorems/886bdec8-b442-5ee1-b6da-ac0497916986
-- title:
--   Unr Per: pow dvd of lift
-- statement:
--   The Unr Per construction uses the pow dvd of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCrystallinePeriodUnramifiedRep.lean#L249-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCrystallinePeriodUnramifiedRep.lean#L249-L279

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLiftsOfNormLeOne
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_42.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallinePeriodUnramifiedRep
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
open scoped Topology
open GlobalTheory GlobalTheory.UnrPer
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.UnramifiedCrys
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.UnrPer.pow_dvd_of_lift {P : LocPrime l} (AI : LocAinf l P) (T : LocTied l P AI) (K : FinExt l)
    (c : ↥(MaximalUnramifiedExtension l)) (hcK : (c : Om l) ∈ K.1) (N : ℕ) (hc : ‖(c : Om l)‖ ≤ (l : ℝ) ^ (-(N : ℤ)))
    (w : Ainf l) (hw : AI.ιA w = algebraMap ↥(MaximalUnramifiedExtension l) P.R.B c) : (l : Ainf l) ^ N ∣ w := by sorry

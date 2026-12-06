-- Prove2me | Theorems.hex_6e.hex_fb.Thm_GlobalTheory_T_galois_factor_tilt_log_bdRPlus
-- name    : GlobalTheory.T.galois_factor_tilt_log_bdRPlus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:10:25.297238+00:00
-- url     : https://prove2.me/theorems/6efb8a3a-0b78-51fe-a01c-f61213fb8e0d
-- title:
--   T: galois factor tilt log bd RPlus
-- statement:
--   The T construction uses the galois factor tilt log bd RPlus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisFactorTiltLogBdRPlusStatement.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisFactorTiltLogBdRPlusStatement.lean#L13-L17

import Mathlib
import Definitions.hex_04.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFactorTiltLogBdRPlus
import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KummerNotCoboundary
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsLogAExtends
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFactorTiltLogBdRPlusStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.galois_factor_tilt_log_bdRPlus : ∀ (l : ℕ) [Fact l.Prime] (C : Core l) (x : Per.Fl l) (g : GQ l) (c : ℤ_[l]),
    (∀ m : ℕ, rootT (Per.σF g x) m = rootT C.ε m ^ (PadicInt.toZModPow m c).val * rootT x m) →
    ∃ e : Per.Fl l, Per.σF g x = x * e ∧ e.untilt = 1 ∧
      Per.IsLog l e (aDp l (Per.zA l c) * C.j C.t) := by sorry

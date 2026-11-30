-- Prove2me | Theorems.hex_7b.hex_87.Thm_Formalism_MainNotions_N_Ln03_Pf_Pf_LvEquiv_grdB_supp
-- name    : Formalism.MainNotions.N.Ln03.Pf.Pf_LvEquiv_grdB_supp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:37:41.637951+00:00
-- url     : https://prove2.me/theorems/7b877fca-5fe2-4300-9d04-edf8fe91f83f
-- title:
--   Pf: Pf Lv Equiv grd B supp
-- statement:
--   The Pf construction uses the Pf Lv Equiv grd B supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvEquiv.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvEquiv.lean#L13-L18

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_41.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {LL Ks : Type} [Field LL] [CommRing Ks] [Algebra LL Ks]

theorem Formalism.MainNotions.N.Ln03.Pf.Pf_LvEquiv_grdB_supp (τ : Ks ≃ₐ[LL] Ks) (a : LLˣ) (x : HahnSeries ℤ Ks) :
    (grdB τ a x).support ⊆ x.support := by sorry

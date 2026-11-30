-- Prove2me | Theorems.hex_51.hex_53.Thm_Formalism_MainNotions_N_Ln03_K8_X_pow_dvd_of_components
-- name    : Formalism.MainNotions.N.Ln03.K8.X_pow_dvd_of_components
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:31:19.826717+00:00
-- url     : https://prove2.me/theorems/5153ae36-8686-5412-ad99-b2faf1179e35
-- title:
--   K8: X pow dvd of components
-- statement:
--   The K8 construction uses the X pow dvd of components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/XPowDvdOfComponents.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/XPowDvdOfComponents.lean#L11-L19

import Definitions.hex_a3.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_GradedClassDecomposition
import Definitions.hex_52.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_DetectPt
import Definitions.hex_76.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_HfracOf
import Definitions.hex_9b.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_XPowDvdOfComponents
import Theorems.hex_a8.hex_a4.Thm_Formalism_ExponentWindows_E_Prim_QQ_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.K8
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct

theorem Formalism.MainNotions.N.Ln03.K8.X_pow_dvd_of_components {ι R : Type} [CommRing R] (F : PowerSeries (ι → R)) (e : ℕ)
    (h : ∀ i, PowerSeries.X ^ e ∣ PowerSeries.map (Pi.evalRingHom (fun _ => R) i) F) :
    PowerSeries.X ^ e ∣ F := by sorry

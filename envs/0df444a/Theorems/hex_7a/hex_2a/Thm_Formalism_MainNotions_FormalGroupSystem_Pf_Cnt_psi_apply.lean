-- Prove2me | Theorems.hex_7a.hex_2a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_psi_apply
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.psi_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:44:42.9057+00:00
-- url     : https://prove2.me/theorems/7a2a7b78-9746-58ee-8f64-c1ee42b9b442
-- title:
--   Cnt: psi apply
-- statement:
--   The Cnt construction uses the psi apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IsLatticeBetween.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IsLatticeBetween.lean#L46-L47

import Definitions.hex_90.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CountLoc
import Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_63.hex_a2.Thm_Formalism_TwoAdicCyclotomicDecomposition_psi_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {n : ℕ}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.psi_apply (g : Matrix (Fin n) (Fin n) Qq) (w : Fin n → W) :
    psi g w = g.mulVec (fun c => algebraMap W Qq (w c)) := by sorry

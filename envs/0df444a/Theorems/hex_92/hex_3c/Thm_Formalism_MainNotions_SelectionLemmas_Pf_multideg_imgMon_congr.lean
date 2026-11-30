-- Prove2me | Theorems.hex_92.hex_3c.Thm_Formalism_MainNotions_SelectionLemmas_Pf_multideg_imgMon_congr
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.multideg_imgMon_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:47:05.109566+00:00
-- url     : https://prove2.me/theorems/923c74c7-69e4-5e42-afcc-3b4fc8aa0c2e
-- title:
--   Pf: multideg img Mon congr
-- statement:
--   The Pf construction uses the multideg img Mon congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SegmentProductDegreeDetermined.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SegmentProductDegreeDetermined.lean#L42-L53

import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Definitions.hex_25.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_AllowedLettersOfLateRows
import Definitions.hex_ef.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SegmentProductDegreeDetermined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {ι ι' : Type} {n : ℕ}

theorem Formalism.MainNotions.SelectionLemmas.Pf.multideg_imgMon_congr (ga : ι → ι') (ep : ι → ℕ) (m m' : ι × Fin n →₀ ℕ)
    (h : ∀ x, multideg m x = multideg m' x) (t : ι') :
    multideg (imgMon (fun v : ι × Fin n => (ga v.1, v.2)) (fun v => ep v.1) m) t =
      multideg (imgMon (fun v : ι × Fin n => (ga v.1, v.2)) (fun v => ep v.1) m') t := by sorry

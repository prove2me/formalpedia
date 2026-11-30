-- Prove2me | Theorems.hex_85.hex_c9.Thm_Formalism_MainNotions_J_lBound_host_of
-- name    : Formalism.MainNotions.J.lBound_host_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:03:20.921719+00:00
-- url     : https://prove2.me/theorems/85c97eda-fee7-56d6-949c-4dfc3bd19da1
-- title:
--   J: l Bound host of
-- statement:
--   The J construction uses the l Bound host of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLb.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLb.lean#L57-L61

import Mathlib
import Definitions.hex_62.hex_e9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLa
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_7d.hex_13.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open NumberField Formalism.HermitianLatticesTheory Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.J.lBound_host_of (D : D7) (h : StandardLattice.gram_det_kernel_dual_lattice D) : ∀ i : ℕ, 2 ≤ i →
    |Real.log (lValEta D.host.E i)| ≤ (D.R.f : ℝ) * Real.log (riemannZeta (i : ℂ)).re := by sorry

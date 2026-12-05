-- Prove2me | Theorems.hex_b8.hex_c4.Thm_GlobalTheory_ThK_Dbl_Box_opp
-- name    : GlobalTheory.ThK.Dbl.Box.opp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:41:55.151716+00:00
-- url     : https://prove2.me/theorems/b8c43843-a3a7-542f-88f7-e1dae89f1397
-- title:
--   Box: opp
-- statement:
--   The Box construction uses the opp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinA.lean#L46-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinA.lean#L46-L76

import Mathlib
import Definitions.hex_95.hex_83.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RealInv
import Definitions.hex_93.hex_b2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped SchwartzMap
open GlobalTheory.ThK.Dbl.Dense Complex
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.ThK.Dbl.Box.opp {f g : 𝓢(V, ℂ)} {m n : V →ₗ[ℝ] V →ₗ[ℝ] ℂ} (hf : Gau f m) (hg : Gau g n) {a b : V} {L L' : V →L[ℝ] ℝ}
    (h1 : dop b L' f = I • dop a L f) (h2 : dop (-b) (-L') g = I • dop a L g) : a = 0 ∧ L = 0 := by sorry

-- Prove2me | Theorems.hex_4c.hex_dd.Thm_GlobalTheory_FrameCmp_agree_scale
-- name    : GlobalTheory.FrameCmp.agree_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:52:41.913414+00:00
-- url     : https://prove2.me/theorems/4cdd4c24-48bc-5da3-b607-6d23db5ef6f4
-- title:
--   Frame Cmp: agree scale
-- statement:
--   The Frame Cmp construction uses the agree scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameChangeTri.lean#L93-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameChangeTri.lean#L93-L103

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLeOfNonarch
import Definitions.hex_79.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameChangeTri
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameCmp
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ)

theorem GlobalTheory.FrameCmp.agree_scale {g n : ℕ} (H H' : Matrix (Fin n) (Fin g) K) {ε r : ℝ} (hr : 1 ≤ r)
    (hag : ∀ u : Fin g → K, supN w (H.mulVec u) ≤ 1 → supN w (H'.mulVec u - H.mulVec u) ≤ ε)
    (u : Fin g → K) (hu : ∀ j, w (H.mulVec u j) ≤ r) (j : Fin n) :
    w (H'.mulVec u j - H.mulVec u j) ≤ r * ε := by sorry

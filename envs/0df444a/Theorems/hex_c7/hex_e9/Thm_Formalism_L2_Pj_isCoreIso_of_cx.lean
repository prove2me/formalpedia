-- Prove2me | Theorems.hex_c7.hex_e9.Thm_Formalism_L2_Pj_isCoreIso_of_cx
-- name    : Formalism.L2.Pj.isCoreIso_of_cx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:07:55.84869+00:00
-- url     : https://prove2.me/theorems/c7e963a2-3a6a-4d46-b78a-d105d1406484
-- title:
--   Pj: is Core Iso of cx
-- statement:
--   The Pj construction uses the is Core Iso of cx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/MapRingEquivTransApply.lean#L153-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/MapRingEquivTransApply.lean#L153-L167

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.Pj.isCoreIso_of_cx (hc : CxIndep D) (T : Core D) (U : ∀ j (σ : T.Q.c.F →+* ℂ), Unf (T.Q.Xo j) T.Q.c σ D.R.r)
    (V : ℕ → (T.Q.c.F →+* ℂ) → HSp D) (dict : ∀ j σ, GA D (V j σ) → Σ k, Frame ((U j σ).X k).Ψ D.R.r)
    (mu : ∀ j σ, GA D (V j σ) → ℂ) (Kf : ∀ j σ, Subgroup (GA D (V j σ))) (h : LawsM T)
    (h' : LawsM { T with U := U, V := V, dict := dict, mu := mu, Kf := Kf }) (j : ℕ) (hj : InR D j) :
    IsCoreIso h h' j (RingEquiv.refl _) (RingEquiv.refl _) id := by sorry

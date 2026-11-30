-- Prove2me | Theorems.hex_49.hex_c3.Thm_Formalism_L2_Pj_hermC_unitary
-- name    : Formalism.L2.Pj.hermC_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:48:11.931665+00:00
-- url     : https://prove2.me/theorems/49c35579-c043-5c90-848f-296d475f4f32
-- title:
--   Pj: herm C unitary
-- statement:
--   The Pj construction uses the herm C unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrameEx.lean#L316-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrameEx.lean#L316-L319

import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGen
import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem Formalism.L2.Pj.hermC_unitary (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (Γ : Matrix (Fin r) (Fin r) ℂ)
    (hu : Γᵀ * G.map τ * Γ.map (starRingEnd ℂ) = G.map τ) (u w : Fin r → ℂ) :
    hermC τ G (Γ *ᵥ u) (Γ *ᵥ w) = hermC τ G u w := by sorry

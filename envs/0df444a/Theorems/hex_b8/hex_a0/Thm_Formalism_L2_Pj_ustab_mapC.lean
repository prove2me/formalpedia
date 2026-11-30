-- Prove2me | Theorems.hex_b8.hex_a0.Thm_Formalism_L2_Pj_ustab_mapC
-- name    : Formalism.L2.Pj.ustab_mapC
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:46:07.431732+00:00
-- url     : https://prove2.me/theorems/b8a00302-4148-5eb7-9a19-a0b2b5929a52
-- title:
--   Pj: ustab map C
-- statement:
--   The Pj construction uses the ustab map C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrameEx.lean#L321-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/FrameEx.lean#L321-L335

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

theorem Formalism.L2.Pj.ustab_mapC {G : Matrix (Fin r) (Fin r) E} {Λ : Submodule (𝓞 E) (Fin r → E)} {γ : GL (Fin r) E}
    (hγ : IsUStab G Λ γ) (τ : E →+* ℂ) :
    ((γ : Matrix (Fin r) (Fin r) E).map τ)ᵀ * G.map τ * ((γ : Matrix (Fin r) (Fin r) E).map τ).map (starRingEnd ℂ) =
      G.map τ := by sorry

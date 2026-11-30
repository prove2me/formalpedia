-- Prove2me | Theorems.hex_87.hex_df.Thm_Formalism_MainNotions_G_CmpJ_mem_ValC_shW
-- name    : Formalism.MainNotions.G.CmpJ.mem_ValC_shW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:28:04.599989+00:00
-- url     : https://prove2.me/theorems/87df3f56-357f-5243-8394-6168e43cb0d4
-- title:
--   Cmp J: mem Val C sh W
-- statement:
--   The Cmp J construction uses the mem Val C sh W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/NrmAMemAdForms.lean#L143-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/NrmAMemAdForms.lean#L143-L160

import Definitions.hex_df.hex_92.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwGen
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau]
variable {S : StepLevel F E σ J T f bad} {emb : Tau → E →+* ℂ} {c : ℤ}

theorem Formalism.MainNotions.G.CmpJ.mem_ValC_shW (hn : 0 < n) (G : Tau → Matrix (Fin n) (Fin n) ℂ) (lam : Tau → DomWeight n) (c : ℤ) (a : ℂ) (ha : a ≠ 0)
    (h : Frames G → ℂ) :
    h ∈ ValC G (fun τ => shW (lam τ) c) ↔ (fun z => a * detF c z * h z) ∈ ValC G lam := by sorry

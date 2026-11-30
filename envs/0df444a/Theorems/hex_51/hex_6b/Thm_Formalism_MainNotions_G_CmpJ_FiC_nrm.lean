-- Prove2me | Theorems.hex_51.hex_6b.Thm_Formalism_MainNotions_G_CmpJ_FiC_nrm
-- name    : Formalism.MainNotions.G.CmpJ.FiC_nrm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:28:01.515991+00:00
-- url     : https://prove2.me/theorems/516b373e-b315-5e68-b44f-81ab234dbd9e
-- title:
--   Cmp J: Fi C nrm
-- statement:
--   The Cmp J construction uses the Fi C nrm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/NrmAMemAdForms.lean#L170-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/NrmAMemAdForms.lean#L170-L181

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

theorem Formalism.MainNotions.G.CmpJ.FiC_nrm (hn : 0 < n) (X : DetTw S emb c) (lam : Tau → DomWeight n) {cls : Type}
    (yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F)) (φ : cls → Frames (gramC J emb) → ℂ) :
    nrm X yc φ ∈ FiC S emb lam yc ↔ φ ∈ FiC S emb (fun τ => shW (lam τ) c) yc := by sorry

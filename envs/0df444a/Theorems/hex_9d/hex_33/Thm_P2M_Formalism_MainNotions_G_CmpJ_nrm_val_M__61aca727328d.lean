-- Prove2me | Theorems.hex_9d.hex_33.Thm_P2M_Formalism_MainNotions_G_CmpJ_nrm_val_M__61aca727328d
-- name    : P2M_Formalism_MainNotions_G_CmpJ_nrm_val_M__61aca727328d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:45:00.958271+00:00
-- url     : https://prove2.me/theorems/9d332e51-979c-5ea7-af8d-b6f406b7ac1d
-- title:
--   P2 M Formalism Main Notions G Cmp J nrm val M  61aca727328d: P2 M Formalism Main Notions G Cmp J nrm val M  61aca727328d
-- statement:
--   The P2 M Formalism Main Notions G Cmp J nrm val M  61aca727328d construction uses the P2 M Formalism Main Notions G Cmp J nrm val M  61aca727328d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/NrmAMemAdForms.lean#L196-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/NrmAMemAdForms.lean#L196-L202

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

theorem P2M_Formalism_MainNotions_G_CmpJ_nrm_val_M__61aca727328d (hn : 0 < n) (a : ℂ) (ha : a ≠ 0) (G : Tau → Matrix (Fin n) (Fin n) ℂ) (lam : Tau → DomWeight n) (c : ℤ)
    (M : Tau → Matrix (Fin n) (Fin n) ℂ) (hM : ∀ τ, IsUnit (M τ).det)
    (Q : MvPolynomial (Tau × Fin n × Fin n) ℂ) (z : Frames G) (v : ℂ)
    (hv : a * detF c z * v = a * ((∏ τ, (M τ).det ^ (-c)) * fnOf G (shiftOf lam) M Q z)) :
    v = fnOf G (shiftOf (fun τ => shW (lam τ) c)) M Q z := by sorry

alias «Formalism».«MainNotions».«G».«CmpJ».«nrm_val_M'» := P2M_Formalism_MainNotions_G_CmpJ_nrm_val_M__61aca727328d

-- Prove2me | Theorems.hex_59.hex_ff.Thm_Formalism_MainNotions_G_CmpJ_nrm_val_M
-- name    : Formalism.MainNotions.G.CmpJ.nrm_val_M
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:34:07.572591+00:00
-- url     : https://prove2.me/theorems/59ffc4bd-bdc4-5651-a664-cc73f53c4434
-- title:
--   Cmp J: nrm val M
-- statement:
--   The Cmp J construction uses the nrm val M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/NrmAMemAdForms.lean#L189-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/NrmAMemAdForms.lean#L189-L194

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

theorem Formalism.MainNotions.G.CmpJ.nrm_val_M (hn : 0 < n) (a : ℂ) (G : Tau → Matrix (Fin n) (Fin n) ℂ) (lam : Tau → DomWeight n) (c : ℤ)
    (M : Tau → Matrix (Fin n) (Fin n) ℂ) (hM : ∀ τ, IsUnit (M τ).det)
    (Q : MvPolynomial (Tau × Fin n × Fin n) ℂ) (z : Frames G) (v : ℂ)
    (hv : v = fnOf G (shiftOf (fun τ => shW (lam τ) c)) M Q z) :
    a * detF c z * v = a * ((∏ τ, (M τ).det ^ (-c)) * fnOf G (shiftOf lam) M Q z) := by sorry

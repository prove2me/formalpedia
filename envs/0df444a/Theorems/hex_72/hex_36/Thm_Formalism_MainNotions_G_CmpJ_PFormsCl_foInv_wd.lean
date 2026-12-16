-- Prove2me | Theorems.hex_72.hex_36.Thm_Formalism_MainNotions_G_CmpJ_PFormsCl_foInv_wd
-- name    : Formalism.MainNotions.G.CmpJ.PFormsCl.foInv_wd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:29:27.682218+00:00
-- url     : https://prove2.me/theorems/7236ba28-4034-5ea1-a973-405abb725c92
-- title:
--   PForms Cl: fo Inv wd
-- statement:
--   The PForms Cl construction uses the fo Inv wd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypFormsCl.lean#L143-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypFormsCl.lean#L143-L159

import Definitions.hex_4e.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypInvLe
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_16.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypFormsCl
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PFormsCl
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms MvPolynomial NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T fT : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {ι : Type} [Fintype ι]
variable (S : StepLevel F E σ J T fT bad) (emb : ι → E →+* ℂ)

theorem Formalism.MainNotions.G.CmpJ.PFormsCl.foInv_wd {y0 : UPts σ J (FiniteAdeleRing (𝓞 F) F)} {v : Formalism.L2.Forms.Frames (gramC J emb) → ℂ} (hv : FoInv S emb y0 v)
    {γa γb : GL (Fin n) E} (ha : γa ∈ UJ (σ : E →+* E) J) (hb : γb ∈ UJ (σ : E →+* E) J) {κa κb : S.U}
    (h : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γa * y0.1 * κa.1 =
      bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γb * y0.1 * κb.1)
    (z : Formalism.L2.Forms.Frames (gramC J emb)) :
    (S.chi κa : ℂ) * v (foTrR emb γa⁻¹ z) = (S.chi κb : ℂ) * v (foTrR emb γb⁻¹ z) := by sorry

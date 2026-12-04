-- Prove2me | Theorems.hex_65.hex_b2.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_isSatVecGL_twDet
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.isSatVecGL_twDet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:13:42.422152+00:00
-- url     : https://prove2.me/theorems/65b2f1fc-a93b-533f-b96f-73ea9df0ed42
-- title:
--   Double Coset Lemmas: is Sat Vec GL tw Det
-- statement:
--   The Double Coset Lemmas construction uses the is Sat Vec GL tw Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/NeZeroOfIsUnifV.lean#L49-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/NeZeroOfIsUnifV.lean#L49-L72

import Definitions.hex_14.hex_8c.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterCongrOfTame
import Definitions.hex_43.hex_fa.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_NeZeroOfIsUnifV
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
variable {ν : (Cv v)ˣ →* ℂˣ} {z : ℂˣ}

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.isSatVecGL_twDet (hν : ¬ IsRam v ν)
    (hz : ∀ ϖ : (Cv v)ˣ, IsUnifV K v (ϖ : Cv v) → ν ϖ = z)
    {ρ : Representation ℂ (GL (Fin n) (Cv v)) V} {x : V} {B : Multiset ℂˣ}
    (h : IsSatVecGL v ρ x B) : IsSatVecGL v (twDet ν ρ) x (B.map (z * ·)) := by sorry

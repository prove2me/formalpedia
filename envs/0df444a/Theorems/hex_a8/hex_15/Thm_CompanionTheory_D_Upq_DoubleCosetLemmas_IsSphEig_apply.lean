-- Prove2me | Theorems.hex_a8.hex_15.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_IsSphEig_apply
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.IsSphEig.apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:57:37.242163+00:00
-- url     : https://prove2.me/theorems/a815231f-05d7-50d2-9504-8b4f7074dd32
-- title:
--   Is Sph Eig: apply
-- statement:
--   The Is Sph Eig construction uses the apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/DosetIndMemHecke.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/DosetIndMemHecke.lean#L27-L33

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_19.hex_f1.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemHecke
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {c : ℕ}

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.IsSphEig.apply {B : Multiset ℂˣ} {m : GL (Fin c) (Cv v)} {lam : ℂ} (h : IsSphEig v B m lam)
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin c) (Cv v)) V} {x : V}
    (hx : IsSatVecGL v ρ x B) : heckeVec ρ (KGL v c) (dosetInd ℂ (KGL v c) m) x = lam • x := by sorry

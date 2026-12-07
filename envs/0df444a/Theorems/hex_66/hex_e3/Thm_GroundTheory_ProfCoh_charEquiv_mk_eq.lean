-- Prove2me | Theorems.hex_66.hex_e3.Thm_GroundTheory_ProfCoh_charEquiv_mk_eq
-- name    : GroundTheory.ProfCoh.charEquiv_mk_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:30:54.355505+00:00
-- url     : https://prove2.me/theorems/66e3b251-3e72-528e-8758-e2f63a3b619b
-- title:
--   Prof Coh: char Equiv mk eq
-- statement:
--   The Prof Coh construction uses the char Equiv mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSFull.lean#L90-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSFull.lean#L90-L97

import Mathlib
import Definitions.hex_b3.hex_49.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGS
import Definitions.hex_fd.hex_c4.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.LocalField Function
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (n : ℕ)
variable {Ω : Type u} [Field Ω] [Algebra K Ω] [IsGalois K Ω]
variable {S n}

theorem GroundTheory.ProfCoh.charEquiv_mk_eq [IsAlgClosure K Ω] (hS : S.Finite) [NeZero n] (h : Odd n ∨ IsTotallyComplex K)
    (χ : ContinuousMonoidHom (galUnramifiedOutside K Ω S) (Multiplicative (ZMod n))) (x : IdeleGroup K)
    (g : Gal(Ω/K))
    (hg : ∀ (y : Ω) (hy : y ∈ maximalAbelianExtension K Ω),
      g y = (artinMap K Ω (IdeleClassGroup.mk K x) ⟨y, hy⟩ : Ω)) :
    charEquiv Ω hS h χ (SIdeleClassGroup.mk S x) =
      χ (AlgEquiv.restrictNormalHom (maxUnramifiedOutside K Ω S) g) := by sorry

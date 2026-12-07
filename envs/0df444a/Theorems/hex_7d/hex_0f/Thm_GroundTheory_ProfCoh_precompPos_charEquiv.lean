-- Prove2me | Theorems.hex_7d.hex_0f.Thm_GroundTheory_ProfCoh_precompPos_charEquiv
-- name    : GroundTheory.ProfCoh.precompPos_charEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:32:02.194522+00:00
-- url     : https://prove2.me/theorems/7d0f95de-7a64-55f9-b2f1-54ef251137d1
-- title:
--   Prof Coh: precomp Pos char Equiv
-- statement:
--   The Prof Coh construction uses the precomp Pos char Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSFull.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSFull.lean#L84-L88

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

theorem GroundTheory.ProfCoh.precompPos_charEquiv [IsAlgClosure K Ω] (hS : S.Finite) [NeZero n]
    (h : Odd n ∨ IsTotallyComplex K)
    (χ : ContinuousMonoidHom (galUnramifiedOutside K Ω S) (Multiplicative (ZMod n))) :
    precompPos S n (charEquiv Ω hS h χ) = charToSIdelePos χ := by sorry

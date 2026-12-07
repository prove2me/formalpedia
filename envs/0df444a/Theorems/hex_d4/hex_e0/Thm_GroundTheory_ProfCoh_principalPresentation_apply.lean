-- Prove2me | Theorems.hex_d4.hex_e0.Thm_GroundTheory_ProfCoh_principalPresentation_apply
-- name    : GroundTheory.ProfCoh.principalPresentation_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:52:51.576356+00:00
-- url     : https://prove2.me/theorems/d4e0e4ad-1bf8-5bf5-8b39-c0de6f97b35b
-- title:
--   Prof Coh: principal Presentation apply
-- statement:
--   The Prof Coh construction uses the principal Presentation apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean#L104-L107

import Mathlib
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
import Definitions.hex_29.hex_cc.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSPresentation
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
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
variable (S)

theorem GroundTheory.ProfCoh.principalPresentation_apply (x : Kˣ) :
    principalPresentation S x =
      (fun w : S ↦ finiteProj w.1 (diagonal K x), Multiplicative.ofAdd (divS S (Additive.ofMul x))) := by sorry

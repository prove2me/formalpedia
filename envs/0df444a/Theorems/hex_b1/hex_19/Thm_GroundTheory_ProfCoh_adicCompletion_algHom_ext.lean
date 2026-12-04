-- Prove2me | Theorems.hex_b1.hex_19.Thm_GroundTheory_ProfCoh_adicCompletion_algHom_ext
-- name    : GroundTheory.ProfCoh.adicCompletion_algHom_ext
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:15.249722+00:00
-- url     : https://prove2.me/theorems/b1191d32-cd37-5a18-8744-1e7ba6ea29a1
-- title:
--   Prof Coh: adic Completion alg Hom ext
-- statement:
--   The Prof Coh construction uses the adic Completion alg Hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L101-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangePlaces.lean#L101-L122

import Mathlib
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Definitions.hex_f7.hex_d2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_IsScalarTowerFiniteSubfieldAlgebraicClosure
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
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
open IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.SemiLocal
open scoped TensorProduct
universe u
noncomputable section
variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {v : HeightOneSpectrum (𝓞 F)}

theorem GroundTheory.ProfCoh.adicCompletion_algHom_ext {B : Type*} [Semiring B] [Algebra F B]
    [Algebra (v.adicCompletion F) B] [IsScalarTower F (v.adicCompletion F) B]
    {w : PlacesOver L v} {f g : w.1.adicCompletion L →ₐ[v.adicCompletion F] B}
    (h : ∀ x : L, f (algebraMap L _ x) = g (algebraMap L _ x)) : f = g := by sorry

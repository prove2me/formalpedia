-- Prove2me | Theorems.hex_a0.hex_65.Thm_GroundTheory_ProfCoh_fixingOfAlgHomMulEquiv_apply
-- name    : GroundTheory.ProfCoh.fixingOfAlgHomMulEquiv_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:52:31.638184+00:00
-- url     : https://prove2.me/theorems/a0653f54-de40-578e-9a53-54f15ca55b21
-- title:
--   Prof Coh: fixing Of Alg Hom Mul Equiv apply
-- statement:
--   The Prof Coh construction uses the fixing Of Alg Hom Mul Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangeMackey.lean#L133-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangeMackey.lean#L133-L137

import Mathlib
import Definitions.hex_53.hex_a7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeDefs
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
import Definitions.hex_09.hex_97.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_CompactSupport
import Definitions.hex_36.hex_c3.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeMackey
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
universe u
noncomputable section
variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {v : HeightOneSpectrum (𝓞 F)} (j : L →ₐ[F] AlgebraicClosure (v.adicCompletion F))

theorem GroundTheory.ProfCoh.fixingOfAlgHomMulEquiv_apply (σ : fixingOfAlgHom j)
    (z : AlgebraicClosure ((placeOfAlgHom j).1.adicCompletion L)) :
    fixingOfAlgHomMulEquiv j σ z =
      closureEquivOfAlgHom j (σ.1 ((closureEquivOfAlgHom j).symm z)) := by sorry

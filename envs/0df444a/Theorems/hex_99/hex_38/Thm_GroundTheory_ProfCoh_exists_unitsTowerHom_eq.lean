-- Prove2me | Theorems.hex_99.hex_38.Thm_GroundTheory_ProfCoh_exists_unitsTowerHom_eq
-- name    : GroundTheory.ProfCoh.exists_unitsTowerHom_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:48:37.921158+00:00
-- url     : https://prove2.me/theorems/9938e25a-aee4-5057-9e74-91e1e579a959
-- title:
--   Prof Coh: exists units Tower Hom eq
-- statement:
--   The Prof Coh construction uses the exists units Tower Hom eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/BrauerInflation.lean#L99-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/BrauerInflation.lean#L99-L111

import Mathlib
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_1f.hex_35.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_d1.hex_2e.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflationDefs
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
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
open CategoryTheory Limits groupCohomology IntermediateField
universe u
variable (K E F : Type u) [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F] [Algebra E F]
  [IsScalarTower K E F] [Normal K E]

theorem GroundTheory.ProfCoh.exists_unitsTowerHom_eq [FiniteDimensional K F] [IsGalois K F] (a : Additive Fˣ)
    (ha : ∀ s ∈ (AlgEquiv.restrictNormalHom (F := K) (K₁ := F) E).ker,
      (galUnits.{u} K F).ρ s a = a) :
    ∃ b, (unitsTowerHom K E F).hom b = a := by sorry

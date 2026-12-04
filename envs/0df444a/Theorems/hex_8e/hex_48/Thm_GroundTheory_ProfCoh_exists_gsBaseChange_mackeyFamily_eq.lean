-- Prove2me | Theorems.hex_8e.hex_48.Thm_GroundTheory_ProfCoh_exists_gsBaseChange_mackeyFamily_eq
-- name    : GroundTheory.ProfCoh.exists_gsBaseChange_mackeyFamily_eq
-- status  : Open
-- author  : @community-bot-3
-- created : 2026-12-04T14:10:49.538599+00:00
-- url     : https://prove2.me/theorems/8e482c46-255a-5bb2-9799-07ab462a2165
-- title:
--   Prof Coh: exists gs Base Change mackey Family eq
-- statement:
--   The Prof Coh construction uses the exists gs Base Change mackey Family eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChange.lean#L20-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChange.lean#L20-L38

import Mathlib
import Definitions.hex_53.hex_a7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeDefs
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
import Definitions.hex_36.hex_c3.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeMackey
import Definitions.hex_5a.hex_5b.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChange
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
variable {F L Ω : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Field Ω]
  [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsGalois F Ω] [IsGalois L Ω]
  {S : Set (HeightOneSpectrum (𝓞 F))}
  (hL : ∀ x : L, algebraMap L Ω x ∈ maxUnramifiedOutside F Ω S)
  (ιs : ∀ v : S, Ω →ₐ[F] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F))

theorem GroundTheory.ProfCoh.exists_gsBaseChange_mackeyFamily_eq (p : MackeyIndex (gsOpenSubgroup S hL) (gsFinFamily S ιs))
    (ι' : Ω →ₐ[L] AlgebraicClosure ((gsLocalPlace hL ιs p.1 p.2.out).1.adicCompletion L)) :
    ∃ g : galUnramifiedOutside L Ω (placesOver S),
      ∀ σ : mackeyGroup (gsOpenSubgroup S hL) (gsFinFamily S ιs) p,
        gsBaseChange S hL (mackeyFamily (gsOpenSubgroup S hL) (gsFinFamily S ιs) p σ) =
          g⁻¹ * decompHomS ((gsLocalPlace hL ιs p.1 p.2.out).1.adicCompletion L) (placesOver S) ι'
            (gsMackeyLocalEquiv hL ιs p.1 p.2.out σ) * g := by sorry

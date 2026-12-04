-- Prove2me | Theorems.hex_c0.hex_58.Thm_GroundTheory_ProfCoh_gsBaseChange_mackeyConj
-- name    : GroundTheory.ProfCoh.gsBaseChange_mackeyConj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:52:54.352788+00:00
-- url     : https://prove2.me/theorems/c0583748-069b-59b8-8838-d8002284838d
-- title:
--   Prof Coh: gs Base Change mackey Conj
-- statement:
--   The Prof Coh construction uses the gs Base Change mackey Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangeMackey.lean#L402-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangeMackey.lean#L402-L427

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
variable {F L Ω : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Field Ω]
  [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsGalois F Ω]
  {S : Set (HeightOneSpectrum (𝓞 F))}
  (hL : ∀ x : L, algebraMap L Ω x ∈ maxUnramifiedOutside F Ω S)
  (ιs : ∀ v : S, Ω →ₐ[F] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F))
variable [IsGalois L Ω]

theorem GroundTheory.ProfCoh.gsBaseChange_mackeyConj (v : S) (x : galUnramifiedOutside F Ω S)
    (σ : mackeySubgroup (gsOpenSubgroup S hL : Subgroup (galUnramifiedOutside F Ω S))
      (gsFinFamily S ιs v).toMonoidHom x) :
    gsBaseChange S hL (mackeyConj (gsOpenSubgroup S hL : Subgroup (galUnramifiedOutside F Ω S))
        (gsFinFamily S ιs v).toMonoidHom x σ) =
      decompHomS ((gsLocalPlace hL ιs v x).1.adicCompletion L) (placesOver S)
        (gsLocalEmbeddingOver hL ιs v x) (gsMackeyLocalEquiv hL ιs v x σ) := by sorry

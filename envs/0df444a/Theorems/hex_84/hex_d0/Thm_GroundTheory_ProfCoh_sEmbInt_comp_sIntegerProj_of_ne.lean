-- Prove2me | Theorems.hex_84.hex_d0.Thm_GroundTheory_ProfCoh_sEmbInt_comp_sIntegerProj_of_ne
-- name    : GroundTheory.ProfCoh.sEmbInt_comp_sIntegerProj_of_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:01:21.826927+00:00
-- url     : https://prove2.me/theorems/84d062df-6717-543b-860b-36a8bc36f58f
-- title:
--   Prof Coh: s Emb Int comp s Integer Proj of ne
-- statement:
--   The Prof Coh construction uses the s Emb Int comp s Integer Proj of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/SDecomposition.lean#L298-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/SDecomposition.lean#L298-L303

import Mathlib
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_f4.hex_24.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Infinite
import Definitions.hex_af.hex_40.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Integral
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
import Definitions.hex_3d.hex_96.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition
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
open CategoryTheory Limits IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
universe u
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Finset (HeightOneSpectrum (𝓞 K)))

theorem GroundTheory.ProfCoh.sEmbInt_comp_sIntegerProj_of_ne {v v' : ↥(S : Set (HeightOneSpectrum (𝓞 K)))ᶜ}
    (h : v ≠ v') : sEmbInt (L := L) S v ≫ sIntegerProj S v' = 0 := by sorry

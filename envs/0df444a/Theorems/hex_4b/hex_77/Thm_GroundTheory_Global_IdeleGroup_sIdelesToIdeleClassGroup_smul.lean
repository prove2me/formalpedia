-- Prove2me | Theorems.hex_4b.hex_77.Thm_GroundTheory_Global_IdeleGroup_sIdelesToIdeleClassGroup_smul
-- name    : GroundTheory.Global.IdeleGroup.sIdelesToIdeleClassGroup_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:33:41.19615+00:00
-- url     : https://prove2.me/theorems/4b77539d-0e70-50b9-b48c-b85ec42d0c76
-- title:
--   Idele Group: s Ideles To Idele Class Group smul
-- statement:
--   The Idele Group construction uses the s Ideles To Idele Class Group smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Galois.lean#L124-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Galois.lean#L124-L127

import Mathlib
import Definitions.hex_0e.hex_3c.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero AdeleBaseChange
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (S : Set (HeightOneSpectrum (𝓞 K)))
omit [NumberField K]

theorem GroundTheory.Global.IdeleGroup.sIdelesToIdeleClassGroup_smul (σ : L ≃ₐ[K] L) (x : sIdeles (placesAbove L S)) :
    sIdelesToIdeleClassGroup (placesAbove L S) (σ • x) =
      σ • sIdelesToIdeleClassGroup (placesAbove L S) x := by sorry

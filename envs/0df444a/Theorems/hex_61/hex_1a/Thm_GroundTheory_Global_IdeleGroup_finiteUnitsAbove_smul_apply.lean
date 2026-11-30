-- Prove2me | Theorems.hex_61.hex_1a.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsAbove_smul_apply
-- name    : GroundTheory.Global.IdeleGroup.finiteUnitsAbove_smul_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:54:23.180402+00:00
-- url     : https://prove2.me/theorems/611abaec-99d7-5de3-bd71-4cbc02ad5662
-- title:
--   Idele Group: finite Units Above smul apply
-- statement:
--   The Idele Group construction uses the finite Units Above smul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Places.lean#L227-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Places.lean#L227-L232

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_74.hex_af.Def_GroundTheory_GlobalFields_IdeleGroups_StandardOpenEquiv
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing RestrictedProduct
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : HeightOneSpectrum (𝓞 K))

theorem GroundTheory.Global.IdeleGroup.finiteUnitsAbove_smul_apply (σ : L ≃ₐ[K] L)
    (y : (w : PlacesOver L v) → (w.1.adicCompletion L)ˣ) (w : PlacesOver L v) :
    (((σ • y) (σ • w) : ((σ • w).1.adicCompletion L)ˣ) : (σ • w).1.adicCompletion L) =
      galEquiv v σ w.1 (σ • w).1 rfl (y w) := by sorry

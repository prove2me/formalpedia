-- Prove2me | Theorems.hex_b1.hex_98.Thm_GroundTheory_Global_Modulus_rayClassArtinEquiv_primeClass
-- name    : GroundTheory.Global.Modulus.rayClassArtinEquiv_primeClass
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:47:08.371226+00:00
-- url     : https://prove2.me/theorems/b1985973-4505-50c5-a582-323edbb72f87
-- title:
--   Modulus: ray Class Artin Equiv prime Class
-- statement:
--   The Modulus construction uses the ray Class Artin Equiv prime Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassField.lean#L134-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassField.lean#L134-L145

import Mathlib
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_17.hex_77.Def_GroundTheory_GlobalFields_ClassFieldConsequences_IdealRayClass
import Definitions.hex_a4.hex_3d.Def_GroundTheory_GlobalFields_ClassFieldConsequences_OpenSubgroup
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_9b.hex_88.Def_GroundTheory_GlobalFields_GlobalArtinMap_ArtinMap
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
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
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal WithZero
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped Pointwise
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K]
open GroundTheory.Global.Modulus
variable (𝔪 : Modulus K)
variable (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

theorem GroundTheory.Global.Modulus.rayClassArtinEquiv_primeClass {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ 𝔪.ideal)
    (w : HeightOneSpectrum (𝓞 (𝔪.rayClassField Ω))) [w.asIdeal.LiesOver v.asIdeal] :
    𝔪.rayClassArtinEquiv Ω (𝔪.primeClass hv) =
      arithFrobAt (𝓞 K) (𝔪.rayClassField Ω ≃ₐ[K] 𝔪.rayClassField Ω) w.asIdeal := by sorry

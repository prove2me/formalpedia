-- Prove2me | Theorems.hex_9e.hex_4e.Thm_GroundTheory_Global_exists_le_rayClassField
-- name    : GroundTheory.Global.exists_le_rayClassField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:46:53.988304+00:00
-- url     : https://prove2.me/theorems/9e4e1280-a971-5d45-8589-7b731dd5456b
-- title:
--   Global: exists le ray Class Field
-- statement:
--   The Global construction uses the exists le ray Class Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassField.lean#L155-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/RayClassField.lean#L155-L162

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

theorem GroundTheory.Global.exists_le_rayClassField (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L] :
    ∃ 𝔪 : Modulus K, L ≤ 𝔪.rayClassField Ω := by sorry

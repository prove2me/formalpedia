-- Prove2me | Theorems.hex_4a.hex_37.Thm_GroundTheory_ProfCoh_CyclotomicLayer_restrictHom_mem_stabilizer
-- name    : GroundTheory.ProfCoh.CyclotomicLayer.restrictHom_mem_stabilizer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:28:55.542516+00:00
-- url     : https://prove2.me/theorems/4a37c411-623a-5983-ace9-92af9ce5b7d1
-- title:
--   Cyclotomic Layer: restrict Hom mem stabilizer
-- statement:
--   The Cyclotomic Layer construction uses the restrict Hom mem stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees.lean#L135-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees.lean#L135-L145

import Mathlib
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Definitions.hex_78.hex_85.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Decomposition
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_f9.hex_f0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees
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
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
  FiniteSubfield IsDedekindDomain
open scoped GroundTheory.LocalField.Abstract Pointwise GroundTheory.Global.SemiLocal
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
variable (K : FiniteSubfield) (r : ℕ+)

theorem GroundTheory.ProfCoh.CyclotomicLayer.restrictHom_mem_stabilizer (P : Ideal (𝓞 ℚ̄)) (g : K.1.fixingSubgroup)
    (hg : (g : Gal(ℚ̄/ℚ)) ∈ MulAction.stabilizer Gal(ℚ̄/ℚ) P) :
    restrictHom (E := cyclotomicLayer K r) g ∈ MulAction.stabilizer Gal((cyclotomicLayer K r).1/K.1)
      (P.comap (ringOfIntegersIncl (cyclotomicLayer K r).1)) := by sorry

-- Prove2me | Theorems.hex_cc.hex_ad.Thm_GroundTheory_ProfCoh_CyclotomicLayer_cyclotomicLayer_le
-- name    : GroundTheory.ProfCoh.CyclotomicLayer.cyclotomicLayer_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:42.244434+00:00
-- url     : https://prove2.me/theorems/ccad1912-59da-5351-b8d2-5cb379dad731
-- title:
--   Cyclotomic Layer: cyclotomic Layer le
-- statement:
--   The Cyclotomic Layer construction uses the cyclotomic Layer le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Layers.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Layers.lean#L84-L85

import Mathlib
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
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
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic FiniteSubfield GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
variable (K : FiniteSubfield) (r : ℕ+)

theorem GroundTheory.ProfCoh.CyclotomicLayer.cyclotomicLayer_le : (cyclotomicLayer K r).1 ≤ K.1 ⊔ zhatField := by sorry

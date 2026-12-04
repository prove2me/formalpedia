-- Prove2me | Theorems.hex_82.hex_99.Thm_GroundTheory_ProfCoh_CyclotomicLayer_exists_prime_liesOver
-- name    : GroundTheory.ProfCoh.CyclotomicLayer.exists_prime_liesOver
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:04.276651+00:00
-- url     : https://prove2.me/theorems/82994218-fc92-5492-9aff-208ff39e6469
-- title:
--   Cyclotomic Layer: exists prime lies Over
-- statement:
--   The Cyclotomic Layer construction uses the exists prime lies Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Decomposition.lean#L116-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Decomposition.lean#L116-L125

import Mathlib
import Definitions.hex_1e.hex_57.Def_GroundTheory_GlobalFields_CyclotomicCharacters_DegreeDecomposition
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Definitions.hex_78.hex_85.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Decomposition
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
open scoped GroundTheory.LocalField.Abstract Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
variable {K : FiniteSubfield} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K.1))

theorem GroundTheory.ProfCoh.CyclotomicLayer.exists_prime_liesOver :
    ∃ p : ℕ, p.Prime ∧ ∀ P : Ideal (𝓞 ℚ̄), P.comap (ringOfIntegersIncl K.1) = v.asIdeal →
      P.LiesOver (Ideal.span {(p : ℤ)}) := by sorry

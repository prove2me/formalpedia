-- Prove2me | Theorems.hex_52.hex_3f.Thm_GroundTheory_ProfCoh_CyclotomicLayer_exists_prime_eq_span
-- name    : GroundTheory.ProfCoh.CyclotomicLayer.exists_prime_eq_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:56.033602+00:00
-- url     : https://prove2.me/theorems/523ff29c-77c5-5937-8b84-38e3df80a781
-- title:
--   Cyclotomic Layer: exists prime eq span
-- statement:
--   The Cyclotomic Layer construction uses the exists prime eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Decomposition.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalDegrees/Decomposition.lean#L90-L99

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

theorem GroundTheory.ProfCoh.CyclotomicLayer.exists_prime_eq_span (J : Ideal ℤ) [hJ : J.IsPrime] (h0 : J ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ J = Ideal.span {(p : ℤ)} := by sorry

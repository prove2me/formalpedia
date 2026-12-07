-- Prove2me | Theorems.hex_50.hex_86.Thm_GroundTheory_Global_units_le_ker_localSymbol_of_isUnramifiedIn
-- name    : GroundTheory.Global.units_le_ker_localSymbol_of_isUnramifiedIn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:18.77621+00:00
-- url     : https://prove2.me/theorems/5086aa4f-8ebc-515d-922e-9f34835de779
-- title:
--   Global: units le ker local Symbol of is Unramified In
-- statement:
--   The Global construction uses the units le ker local Symbol of is Unramified In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/TrivialModulus.lean#L68-L72

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_de.hex_a0.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_Unramified
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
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
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped nonZeroDivisors
noncomputable section
universe u
variable (K : Type*) [Field K] [NumberField K] (L : Type*) [Field L] [Algebra K L]
variable [NumberField L]
variable [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]

theorem GroundTheory.Global.units_le_ker_localSymbol_of_isUnramifiedIn (v : HeightOneSpectrum (𝓞 K))
    (h : Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    (Submonoid.ofClass (v.adicCompletionIntegers K)).units ≤ (localSymbol L v).ker := by sorry

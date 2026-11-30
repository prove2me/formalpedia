-- Prove2me | Theorems.hex_ac.hex_23.Thm_GlobalTheory_InertiaPowers_finiteIndex_stabilizer
-- name    : GlobalTheory.InertiaPowers.finiteIndex_stabilizer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:07:54.912712+00:00
-- url     : https://prove2.me/theorems/ac235bd1-afdd-4f50-8b26-7f604100a914
-- title:
--   Inertia Powers: finite Index stabilizer
-- statement:
--   The Inertia Powers construction uses the finite Index stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexStabilizer.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteIndexStabilizer.lean#L8-L21

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_ce.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharInertiaSurjective
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.InertiaPowers

theorem GlobalTheory.InertiaPowers.finiteIndex_stabilizer (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (x : Ω) :
    (MulAction.stabilizer (G ℚ Ω) x).FiniteIndex := by sorry

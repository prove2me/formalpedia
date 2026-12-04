-- Prove2me | Theorems.hex_51.hex_8a.Thm_UpperTheory_TP_RP_Der_fact_choose
-- name    : UpperTheory.TP.RP.Der.fact_choose
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:48:15.086305+00:00
-- url     : https://prove2.me/theorems/518a3b55-4590-5412-9ca6-aa06c0f5ef27
-- title:
--   Der: fact choose
-- statement:
--   The Der construction uses the fact choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/ExpDer.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/ExpDer.lean#L20-L29

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_70.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExpDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RealLift
noncomputable section
open UpperTheory UpperTheory.TP UpperTheory.TP.RP UpperTheory.TP.RP.Der
variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem UpperTheory.TP.RP.Der.fact_choose {i j : ℕ} :
    (((i + j).factorial : ℂ))⁻¹ * ((i + j).choose i : ℂ) = ((i.factorial : ℂ))⁻¹ * ((j.factorial : ℂ))⁻¹ := by sorry

-- Prove2me | Theorems.hex_ce.hex_a9.Thm_GlobalTheory_Ord2_GwIneq_isPlaceOver_Av
-- name    : GlobalTheory.Ord2.GwIneq.isPlaceOver_Av
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T14:29:50.706411+00:00
-- url     : https://prove2.me/theorems/cea9778b-f19b-5de9-83b5-4f78efebdb62
-- title:
--   Gw Ineq: is Place Over Av
-- statement:
--   The Gw Ineq construction uses the is Place Over Av property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousMatQApply.lean#L209-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousMatQApply.lean#L209-L213

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
variable [IsAlgClosure ℚ Ω]

theorem GlobalTheory.Ord2.GwIneq.isPlaceOver_Av (A : ValuationSubring Ω) (S : Finset Pl) (v : S) : IsPlaceOver (Av A S v) v.1 := by sorry

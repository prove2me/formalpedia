-- Prove2me | Theorems.hex_a4.hex_9d.Thm_GlobalTheory_Ord2_ResidualCocycleReduction_redL_add_l_mul
-- name    : GlobalTheory.Ord2.ResidualCocycleReduction.redL_add_l_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:58:31.433474+00:00
-- url     : https://prove2.me/theorems/a49dde48-b0bc-5c28-aa53-cd78ddbcd59b
-- title:
--   Residual Cocycle Reduction: red L add l mul
-- statement:
--   The Residual Cocycle Reduction construction uses the red L add l mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducedSelmerCochainMemContinuousCocyclesOfCont.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ReducedSelmerCochainMemContinuousCocyclesOfCont.lean#L13-L16

import Mathlib
import Definitions.hex_12.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResPlaneSmulEqZero
import Definitions.hex_eb.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralGaloisRepLocallyConstantModPrimePowStatement
import Definitions.hex_ef.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducedSelmerCochainMemContinuousCocyclesOfCont
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.ResidualCocycleReduction
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.ResidualCocycleReduction.redL_add_l_mul (c : Coef l) {x d : Qbar l} (hx : x ∈ c.O) (hd : d ∈ c.O) :
    redL c (x + (l : Qbar l) * d) = redL c x := by sorry

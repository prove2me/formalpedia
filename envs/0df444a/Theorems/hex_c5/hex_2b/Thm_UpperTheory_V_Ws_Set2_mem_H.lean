-- Prove2me | Theorems.hex_c5.hex_2b.Thm_UpperTheory_V_Ws_Set2_mem_H
-- name    : UpperTheory.V.Ws.Set2.mem_H
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:42:40.179685+00:00
-- url     : https://prove2.me/theorems/c52ba76e-c71a-5363-8085-26836ee3f701
-- title:
--   Set2: mem H
-- statement:
--   The Set2 construction uses the mem H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FrobeniusFields/ExistsResQ.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FrobeniusFields/ExistsResQ.lean#L58-L60

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_d5.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_ExistsResQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}
open UpperTheory.V.Ws.Set2
variable {D : Raw Ω c} (X : Set2 D)

theorem UpperTheory.V.Ws.Set2.mem_H {g : G ℚ Ω} :
    g ∈ X.H ↔ Raw.bar D.Psi g = ((X.φ g : ℤ) : ResidueField c.O) ∧ X.η g = X.η' g ∧ X.κ g = 1 := by sorry

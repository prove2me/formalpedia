-- Prove2me | Theorems.hex_c3.hex_f2.Thm_UpperTheory_V_Ws_resQ_Ine
-- name    : UpperTheory.V.Ws.resQ_Ine
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:42:22.462502+00:00
-- url     : https://prove2.me/theorems/c3f29bb8-c9dc-5211-ac5e-bf64c2c5be5c
-- title:
--   Ws: res Q Ine
-- statement:
--   The Ws construction uses the res Q Ine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FrobeniusFields/ExistsResQ.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/FrobeniusFields/ExistsResQ.lean#L89-L90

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

theorem UpperTheory.V.Ws.resQ_Ine (F : IntermediateField ℚ Ω) [NumberField F] (A : ValuationSubring Ω) (g : G F Ω) :
    g ∈ Ine (F := F) A ↔ resQ F g ∈ Ine (F := ℚ) A := by sorry

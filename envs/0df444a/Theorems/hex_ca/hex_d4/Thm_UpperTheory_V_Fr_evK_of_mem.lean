-- Prove2me | Theorems.hex_ca.hex_d4.Thm_UpperTheory_V_Fr_evK_of_mem
-- name    : UpperTheory.V.Fr.evK_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:48:12.712257+00:00
-- url     : https://prove2.me/theorems/cad42ae7-c655-5d5f-99b0-0630c0b1437e
-- title:
--   Fr: ev K of mem
-- statement:
--   The Fr construction uses the ev K of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/PresDefs.lean#L132-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/PresDefs.lean#L132-L133

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_79.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PresDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3
open UpperTheory UpperTheory.V UpperTheory.V.Fr
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k]
variable {F : Frame l k} {n : ℕ}
variable (O : Type) [CommRing O] [IsLocalRing O]
variable {O}

theorem UpperTheory.V.Fr.evK_of_mem {C : Type} [CommRing C] [Algebra O C] {K : Ideal C} (u : K →ₗ[O] ResidueField O) {x : C}
    (h : x ∈ K) : evK K u x = u ⟨x, h⟩ := by sorry

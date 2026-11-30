-- Prove2me | Theorems.hex_ae.hex_df.Thm_UpperTheory_V_Fr_borelProjection_isTwoCocycle
-- name    : UpperTheory.V.Fr.borelProjection_isTwoCocycle
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:04:42.385761+00:00
-- url     : https://prove2.me/theorems/aedf19cc-96ee-5ee8-85ec-8d383f11e5f9
-- title:
--   Fr: borel Projection is Two Cocycle
-- statement:
--   The Fr construction uses the borel Projection is Two Cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/BorelProjectionIsTwoCocycle.lean#L11-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/BorelProjectionIsTwoCocycle.lean#L11-L76

import Definitions.hex_79.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PresDefs
import Definitions.hex_dc.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LcMatrix
import Definitions.hex_2f.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_MapThetaLie
import Definitions.hex_9e.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_BorelProjectionIsTwoCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.borelProjection_isTwoCocycle :
    ∀ {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] {F : Frame l k} {C₀ n : ℕ}, F.Ok C₀ → ∀ (O : Type) [CommRing O] [IsLocalRing O], ∀ (C' : Type) [CommRing C'] [Algebra O C'] [IsCO O C'] (C : Type) [CommRing C] [Algebra O C] [IsCO O C] (p : C' →ₐ[O] C) (B : Box F n C) (D : SetLift p B) (u : RingHom.ker p →ₗ[O] ResidueField O), maximalIdeal C' * RingHom.ker p = ⊥ → ∀ s t r, (B.bar O).ad s ((D.co u).1 (t, r)) + (D.co u).1 (s, t * r) = (D.co u).1 (s * t, r) + (D.co u).1 (s, t) := by sorry

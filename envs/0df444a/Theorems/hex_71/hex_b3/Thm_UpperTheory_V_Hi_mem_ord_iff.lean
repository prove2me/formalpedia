-- Prove2me | Theorems.hex_71.hex_b3.Thm_UpperTheory_V_Hi_mem_ord_iff
-- name    : UpperTheory.V.Hi.mem_ord_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:31:47.597802+00:00
-- url     : https://prove2.me/theorems/71b38fdf-5bb2-4c52-b757-7c93096c3526
-- title:
--   Hi: mem ord iff
-- statement:
--   The Hi construction uses the mem ord iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/OrdFree.lean#L263-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/OrdFree.lean#L263-L293

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_SpStab
import Definitions.hex_a4.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsOrdinaryProjectorOfEventuallyPeriodic
import Definitions.hex_f0.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsLinearPreimageOfSuccessiveApproximation
import Definitions.hex_c6.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsAdicLimitMemAutomorphicSpace
import Definitions.hex_39.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UOperatorPowEventuallyInvariantModPow
import Definitions.hex_bc.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFiniteIwahoriDoubleCosetRepresentatives
import Definitions.hex_82.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemValInOfInvariantAndValuesMemPow
import Definitions.hex_19.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsSectionAutomorphicSpaceWithPrescribedValue
import Definitions.hex_ea.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {A : Type} [CommRing A] [IsCNL A] {m : ℕ}

theorem UpperTheory.V.Hi.mem_ord_iff (τ : X.Ub →* GL (Fin m) A) (θ : X.I.T →* Aˣ) (U : Subgroup X.Ub) (f : X.Fn A m) :
    f ∈ X.Ord τ θ U ↔ f ∈ X.Sp τ θ U ∧ ∀ k, ∃ n : ℕ, (X.U A m X.I.z ^ (n + 1)) f - f ∈ X.valIn A m k := by sorry

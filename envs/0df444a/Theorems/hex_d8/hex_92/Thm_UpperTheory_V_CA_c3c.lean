-- Prove2me | Theorems.hex_d8.hex_92.Thm_UpperTheory_V_CA_c3c
-- name    : UpperTheory.V.CA.c3c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:18:43.266951+00:00
-- url     : https://prove2.me/theorems/d892246e-7ba4-49a5-9fe2-4b1c3b9f909b
-- title:
--   CA: c3c
-- statement:
--   The CA construction uses the c3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/KStableHighestWeightVector.lean#L56-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/KStableHighestWeightVector.lean#L56-L86

import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_cd.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_CplUniq
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.TensorProduct.Quotient
import Definitions.hex_87.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_KStableHighestWeightVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.CA ReciprocityTheory.CA

theorem UpperTheory.V.CA.c3c :
    ∀ {C R : Type} [CommRing C] [IsNoetherianRing C] [CommRing R] [Algebra C R] [IsLocalRing R] (x : Ideal C) [x.IsMaximal], IsCplAt x R → (∀ I : Ideal C, ringKrullDim (R ⧸ I.map (algebraMap C R)) = dimAt x I) ∧ ∀ (I : Ideal C) (q : Ideal R), I ≤ q.comap (algebraMap C R) → ringKrullDim (R ⧸ q) ≤ dimAt x I := by sorry

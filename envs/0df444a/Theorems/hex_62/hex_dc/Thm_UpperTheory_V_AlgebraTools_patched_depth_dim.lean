-- Prove2me | Theorems.hex_62.hex_dc.Thm_UpperTheory_V_AlgebraTools_patched_depth_dim
-- name    : UpperTheory.V.AlgebraTools.patched_depth_dim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T03:48:39.269153+00:00
-- url     : https://prove2.me/theorems/62dc6aa9-008f-5467-b7d7-e87d90f0c2d2
-- title:
--   Algebra Tools: patched depth dim
-- statement:
--   The Algebra Tools construction uses the patched depth dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCmPatch.lean#L9-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCmPatch.lean#L9-L38

import Mathlib
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_e6.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDepthCat
import Definitions.hex_9d.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaDimFin
import Definitions.hex_32.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaEquidim
import Definitions.hex_06.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCmPatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing

theorem UpperTheory.V.AlgebraTools.patched_depth_dim :
    ∀ (L B : Type) [CommRing L] [IsRegularLocalRing L] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
      [Algebra L B] [IsLocalHom (algebraMap L B)] (M : Type) [AddCommGroup M] [Module B M] [Module L M]
      [IsScalarTower L B M] [Module.Finite B M] [Nontrivial M] (r e : ℕ) (y : Fin r → B),
      ringKrullDim L = e → (∀ i, y i ∈ maximalIdeal B) → GlobalTheory.IsQuasiRegularSeq M y →
      Module.Free L (M ⧸ Ideal.span (Set.range y) • (⊤ : Submodule B M)) →
      Module.Finite L (M ⧸ Ideal.span (Set.range y) • (⊤ : Submodule B M)) →
      (∃ xs : List B, xs.length = r + e ∧ (∀ x ∈ xs, x ∈ maximalIdeal B) ∧ RingTheory.Sequence.IsRegular M xs) ∧
      ∀ Z ∈ (Module.annihilator B M).minimalPrimes, ringKrullDim (B ⧸ Z) = ((r + e : ℕ) : WithBot ℕ∞) := by sorry

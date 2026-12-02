-- Prove2me | Theorems.hex_5f.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_proIso_of_unimodular_alternating
-- name    : GlobalTheory.CompanionTheory.Ar.proIso_of_unimodular_alternating
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:19:29.382988+00:00
-- url     : https://prove2.me/theorems/5f94ac4b-dd56-58bc-9d01-09a1acf9a31a
-- title:
--   Ar: pro Iso of unimodular alternating
-- statement:
--   The Ar construction uses the pro Iso of unimodular alternating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FreeIntOfProjectiveRingOfIntegers.lean#L27-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FreeIntOfProjectiveRingOfIntegers.lean#L27-L37

import Mathlib
import Definitions.hex_f3.hex_c2.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ProIsoAt
import Definitions.hex_4c.hex_00.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProIsometryOfLocalIsometriesStatement
import Definitions.hex_b5.hex_64.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CmProjectiveModulePairingPStatement
import Definitions.hex_62.hex_92.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicIsometryEquivarianceStatement
import Definitions.hex_4d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FreeIntOfProjectiveRingOfIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.proIso_of_unimodular_alternating :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (bar : 𝓞 E ≃+* 𝓞 E), (∀ a : 𝓞 E, ((bar a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) → Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E) → ∀ (L L' : Type) [AddCommGroup L] [Module (𝓞 E) L] [Module.Finite (𝓞 E) L] [Module.Projective (𝓞 E) L] [AddCommGroup L'] [Module (𝓞 E) L'] [Module.Finite (𝓞 E) L'] [Module.Projective (𝓞 E) L'] (B : LinearMap.BilinForm ℤ L) (B' : LinearMap.BilinForm ℤ L'), Module.finrank (𝓞 E) L = Module.finrank (𝓞 E) L' → (∀ x, B x x = 0) → Function.Bijective B → (∀ (a : 𝓞 E) x y, B (a • x) y = B x (bar a • y)) → (∀ x, B' x x = 0) → Function.Bijective B' → (∀ (a : 𝓞 E) x y, B' (a • x) y = B' x (bar a • y)) → Nonempty (ProIso (𝓞 E) B B') := by sorry

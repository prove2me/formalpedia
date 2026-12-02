-- Prove2me | Theorems.hex_7b.hex_56.Thm_UpperTheory_V_FW_hMinus
-- name    : UpperTheory.V.FW.hMinus
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:18:59.170279+00:00
-- url     : https://prove2.me/theorems/7b56ae48-554c-52e3-8e31-6d0e4d64b82b
-- title:
--   FW: h Minus
-- statement:
--   The FW construction uses the h Minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/HMinus.lean#L135-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/FerreroWashingtonIndex/HMinus.lean#L135-L163

import Definitions.hex_1e.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_CycRepApply
import Definitions.hex_cd.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_RealGen
import Definitions.hex_7a.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_Mk0PrincipalEqOne
import Definitions.hex_e5.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_HMinus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Stick UpperTheory.V.FW
open scoped nonZeroDivisors

theorem UpperTheory.V.FW.hMinus :
    ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (ι : Type) [Finite ι] (e : ι → K →+* ℂ) (V : AddSubgroup (ι → ZMod 2)), UnrFin K → Function.Surjective (IsCMField.unitsMulComplexConjInv K) → Function.Surjective e → (∀ a : K, cE K a = a → sgn e a ∈ V) → (difR (clMap (cE K))).relIndex (minK (clMap (cE K))) ≤ (sgnE e).relIndex V := by sorry

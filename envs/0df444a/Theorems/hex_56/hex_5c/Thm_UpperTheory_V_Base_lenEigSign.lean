-- Prove2me | Theorems.hex_56.hex_5c.Thm_UpperTheory_V_Base_lenEigSign
-- name    : UpperTheory.V.Base.lenEigSign
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:46.245355+00:00
-- url     : https://prove2.me/theorems/565c41bd-c80c-4700-a107-1824d68cf593
-- title:
--   Base: len Eig Sign
-- statement:
--   The Base construction uses the len Eig Sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/LenEigSign.lean#L7-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/SelmerTransport/LenEigSign.lean#L7-L76

import Definitions.hex_31.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_RestrictionMemInvariantH1
import Definitions.hex_41.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_LenEigVia
import Definitions.hex_06.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_LenEigSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal UpperTheory.V.Base
set_option maxHeartbeats 200000

theorem UpperTheory.V.Base.lenEigSign :
    ∀ (O W Q N : Type) [CommRing O] [IsDomain O] [Group W] [CommGroup Q] [Finite Q] [HasEnoughRootsOfUnity O (Monoid.exponent Q)]
      [Fintype (Q →* Oˣ)] [AddCommGroup N] [Module O N] (π : Representation O W N) (p : W →* Q), Function.Surjective p →
      (∀ g, p g = 1 → ∀ x, π g x = x) →
      IsUnit (2 : O) → ∀ (c : W) (s : Oˣ), p c * p c = 1 → s * s = 1 → ∀ T : Finset (Q →* Oˣ), (∀ ψ, ψ (p c) = s → ψ ∈ T) →
      Module.length O (Module.End.eigenspace (π c) (s : O)) ≤ ∑ ψ ∈ T, Module.length O (eig π (ψ.comp p)) := by sorry

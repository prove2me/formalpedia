-- Prove2me | Theorems.hex_85.hex_42.Thm_UpperTheory_V_Odd_adjKill
-- name    : UpperTheory.V.Odd.adjKill
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:28:03.259075+00:00
-- url     : https://prove2.me/theorems/85425d29-6b7e-5300-8a8d-0fce34ac14c0
-- title:
--   Odd: adj Kill
-- statement:
--   The Odd construction uses the adj Kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/AdjKill.lean#L6-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/AdjKill.lean#L6-L16

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_e5.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_AlgebraMapSignedInvolutionQuotientDetMemSpan
import Definitions.hex_5a.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_AdjKill
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd

theorem UpperTheory.V.Odd.adjKill :
    ∀ (A Γ X : Type) [CommRing A] [CommGroup Γ] [Finite Γ] [AddCommGroup X] [Module A X] (π : Representation A Γ X) (c : Γ) (ε : ℤ), c * c = 1 → c ≠ 1 → ε * ε = 1 → ∀ (z : MonoidAlgebra A Γ) (x : X), π c x = (ε : A) • x → π.asAlgebraHom z x = 0 → detR c ε z • x = 0 := by sorry

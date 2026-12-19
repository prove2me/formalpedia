-- Prove2me | Theorems.hex_66.hex_fd.Thm_UpperTheory_V_Ws_Lk_ochOf
-- name    : UpperTheory.V.Ws.Lk.ochOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T14:59:24.004881+00:00
-- url     : https://prove2.me/theorems/66fd1b20-d210-55da-b98b-fc690467a584
-- title:
--   Lk: och Of
-- statement:
--   The Lk construction uses the och Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/UnipotentIdempotents/OchOf.lean#L6-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/UnipotentIdempotents/OchOf.lean#L6-L62

import Definitions.hex_a4.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_UnipotentIdempotents_TCont
import Definitions.hex_f6.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AutomorphicCharacters_AuChi
import Definitions.hex_3f.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_UnipotentIdempotents_OchOf
import Theorems.hex_2f.hex_47.Thm_Formalism_BehrendSets_E4_residue
import Theorems.hex_d4.hex_bd.Thm_Formalism_HermitianLatticeCounting_Final_S8_residue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp UpperTheory.V.Ws.Lk

theorem UpperTheory.V.Ws.Lk.ochOf :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {D : Raw Ω c} {T : Tower D} (Q : QCh T) (c' : Coef l) (h : c.O ≤ c'.O) (κ β : G T.L Ω →* c'.Oˣ), toQ κ = Q.κ → toQ β = Q.β → (AdicCont (maximalIdeal c'.O) fun g => (κ g : c'.O)) → (AdicCont (maximalIdeal c'.O) fun g => (β g : c'.O)) → (∀ g, residue c'.O (β g) = 1) → Nonempty (OCh T c' h) := by sorry

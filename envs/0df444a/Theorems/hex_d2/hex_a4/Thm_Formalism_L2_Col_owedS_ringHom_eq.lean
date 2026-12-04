-- Prove2me | Theorems.hex_d2.hex_a4.Thm_Formalism_L2_Col_owedS_ringHom_eq
-- name    : Formalism.L2.Col.owedS_ringHom_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:18:34.112643+00:00
-- url     : https://prove2.me/theorems/d2a42269-789d-5fd4-a7b5-ec645b54a137
-- title:
--   Col: owed S ring Hom eq
-- statement:
--   The Col construction uses the owed S ring Hom eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L27-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L27-L88

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV

theorem Formalism.L2.Col.owedS_ringHom_eq {A B : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDomain B] [IsNoetherianRing B]
    (φ φ' : A →+* B) (w : Ideal B) (hw : w ≠ ⊤) (P : Ideal A) [hPp : P.IsPrime] (hP0 : P ≠ ⊥)
    (hφ : ∀ x ∈ P, φ x ∈ w) (hφ' : ∀ x ∈ P, φ' x ∈ w) (p : ℕ) (hp : (p : A) ∈ P) (hp2 : (p : A) ∉ P ^ 2)
    (hZ : ∀ x : A, ∃ a : ℤ, x - (a : A) ∈ P) : φ = φ' := by sorry

-- Prove2me | Theorems.hex_ac.hex_2e.Thm_GlobalTheory_T_hasTameBlockCharacter_typePlace_not_over_l
-- name    : GlobalTheory.T.hasTameBlockCharacter_typePlace_not_over_l
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:08:45.435092+00:00
-- url     : https://prove2.me/theorems/ac2ecc93-586a-5c30-8bee-3cc8377654e7
-- title:
--   T: has Tame Block Character type Place not over l
-- statement:
--   The T construction uses the has Tame Block Character type Place not over l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasTameBlockCharacterTypePlaceNotOverLStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasTameBlockCharacterTypePlaceNotOverLStatement.lean#L7-L11

import Mathlib
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTameBlockCharacterTypePlaceNotOverL
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_49.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTameBlockCharacterTypePlaceNotOverLStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasTameBlockCharacter_typePlace_not_over_l : GlobalTheory.Published.GlobalArtinReciprocity → ∀ (D : D7) (cf : CharFrame D) (b0 b1 : Big D)
    (Sx : Finset (PlE D.host)) (T : TwR D.LL0 D.nd) (Sp : RingSpec D cf b0 b1 Sx T) (i : T.Tw) (j : ℕ) (b : Bool)
    (kv : Σ kk : Fin 2, D.nd.PlG kk), 1 ≤ j → j ≤ D.R.m → NX.pG D kv ∉ placesOver D.host.E (T.l i) →
    TauTameT D T i j b kv := by sorry

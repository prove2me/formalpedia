-- Prove2me | Theorems.hex_76.hex_c7.Thm_Formalism_MainNotions_G_ColumnFamilies_standardPath_basis_any_ring
-- name    : Formalism.MainNotions.G.ColumnFamilies.standardPath_basis_any_ring
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:02:41.294218+00:00
-- url     : https://prove2.me/theorems/76c7b27d-fcef-5322-aac4-32e3c086ac03
-- title:
--   Column Families: standard Path basis any ring
-- statement:
--   The Column Families construction uses the standard Path basis any ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/StandardPathBasisAnyRing.lean#L11-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/StandardPathBasisAnyRing.lean#L11-L45

import Definitions.hex_64.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissiblePolynomialBasisProv
import Definitions.hex_bb.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_StandardPathBasisAnyRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.ColumnFamilies.standardPath_basis_any_ring (R : Type) [CommRing R] (N n : ℕ) (LL : Letters (Fin N)) (B : Fin N → ℕ) :
    LinearIndependent R (fun x : {x : PPath n N LL B × (ℤ → Finset (Fin n)) // IsSt x.1.mu x.2} =>
      Psi R x.1.1.mu x.1.2) ∧
    Submodule.span R {G | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n), IsSt P.mu I ∧ G = Psi R P.mu I} =
      Pol R n B := by sorry

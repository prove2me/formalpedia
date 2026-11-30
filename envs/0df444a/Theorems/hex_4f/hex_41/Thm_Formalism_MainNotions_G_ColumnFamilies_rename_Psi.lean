-- Prove2me | Theorems.hex_4f.hex_41.Thm_Formalism_MainNotions_G_ColumnFamilies_rename_Psi
-- name    : Formalism.MainNotions.G.ColumnFamilies.rename_Psi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:42:06.454318+00:00
-- url     : https://prove2.me/theorems/4f41bc7b-9a7d-5f29-ac93-80d16450ebbe
-- title:
--   Column Families: rename Psi
-- statement:
--   The Column Families construction uses the rename Psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ExtendByZeroRestrictOfVanish.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/ExtendByZeroRestrictOfVanish.lean#L90-L95

import Definitions.hex_9f.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_PeBnOfLt
import Definitions.hex_de.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ExtendByZeroRestrictOfVanish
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.ColumnFamilies.rename_Psi (hT : RestPathTo) (hF : RestPathFrom) (hS : RestStd) (hP : RestPsi) (R : Type) [CommRing R]
    {n N : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} (x : WIdx n N LL B) :
    rename (iv N n) (Psi R x.1.1.mu x.1.2) =
      Formalism.InvariantFactorPaths.GelfandTsetlinBases.psiFam R n N (isV LL) (Bn B) (e17 hT hF hS n N LL B x) := by sorry

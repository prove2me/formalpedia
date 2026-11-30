-- Prove2me | Theorems.hex_5c.hex_2a.Thm_Formalism_MainNotions_G_ColumnFamilies_standardPath_index_finite
-- name    : Formalism.MainNotions.G.ColumnFamilies.standardPath_index_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:32.417171+00:00
-- url     : https://prove2.me/theorems/5c2a70b8-a488-59ce-a961-66b23e256e46
-- title:
--   Column Families: standard Path index finite
-- statement:
--   The Column Families construction uses the standard Path index finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/StandardPathBasisAnyRing.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/StandardPathBasisAnyRing.lean#L47-L50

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

theorem Formalism.MainNotions.G.ColumnFamilies.standardPath_index_finite (N n : ℕ) (LL : Letters (Fin N)) (B : Fin N → ℕ) :
    Finite {x : PPath n N LL B × (ℤ → Finset (Fin n)) // IsSt x.1.mu x.2} := by sorry

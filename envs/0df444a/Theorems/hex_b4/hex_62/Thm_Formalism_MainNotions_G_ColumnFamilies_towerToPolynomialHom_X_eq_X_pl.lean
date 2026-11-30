-- Prove2me | Theorems.hex_b4.hex_62.Thm_Formalism_MainNotions_G_ColumnFamilies_towerToPolynomialHom_X_eq_X_pl
-- name    : Formalism.MainNotions.G.ColumnFamilies.towerToPolynomialHom_X_eq_X_pl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:17:31.973566+00:00
-- url     : https://prove2.me/theorems/b462f402-4c42-5ae8-802e-85043090d055
-- title:
--   Column Families: tower To Polynomial Hom X eq X pl
-- statement:
--   The Column Families construction uses the tower To Polynomial Hom X eq X pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DisjointRestrictSupportOfDisjoint.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DisjointRestrictSupportOfDisjoint.lean#L69-L70

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_b5.hex_74.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DisjointRestrictSupportOfDisjoint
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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt
variable (R : Type) [CommRing R] (N r K : ℕ)

theorem Formalism.MainNotions.G.ColumnFamilies.towerToPolynomialHom_X_eq_X_pl (v : Fin N × Fin r) : towerToPolynomialHom R N r K (X v) = X (plVar (K := K) v) := by sorry

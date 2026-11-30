-- Prove2me | Theorems.hex_8a.hex_e1.Thm_Formalism_MainNotions_LemmaBAlt_B2_mkDat_o
-- name    : Formalism.MainNotions.LemmaBAlt.B2.mkDat_o
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:14:12.408128+00:00
-- url     : https://prove2.me/theorems/8ae15622-ca3b-5f9d-9631-9e3ae17877ce
-- title:
--   B2: mk Dat o
-- statement:
--   The B2 construction uses the mk Dat o property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L837-L848
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/EqEmptyIffSplit.lean#L837-L848

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable (R : Type*) [CommRing R] {N r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.B2.mkDat_o (LL : Letters (Fin N)) (B : Fin N → ℕ) (om : Fin N → ℕ) (hom : StrictAnti om) (hpos : ∀ i, 0 < om i)
    (P : PPath (r + K) N LL B) (c : ℤ) : (mkDat R LL B om hom hpos P c).o N = oc om P.mu c := by sorry

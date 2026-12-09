-- Prove2me | Theorems.hex_d3.hex_47.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_one_submatrix_cast
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.one_submatrix_cast
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:00:03.562853+00:00
-- url     : https://prove2.me/theorems/d3474dba-c93c-576e-bf9e-8bb7aa0ebef4
-- title:
--   Genus Gluing: one submatrix cast
-- statement:
--   The Genus Gluing construction uses the one submatrix cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXRen.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXRen.lean#L50-L53

import Definitions.hex_b8.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsDef
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {p f : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p f) O]

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.one_submatrix_cast {k k' : ℕ} (hk : k = k') :
    (1 : Matrix (Fin k') (Fin k') (WF p f)).submatrix (Fin.cast hk) (Fin.cast hk) = 1 := by sorry

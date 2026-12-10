-- Prove2me | Theorems.hex_8b.hex_d7.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_one
-- name    : Formalism.MainNotions.ColumnSystems.Pf.IsMono.one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:39:05.071122+00:00
-- url     : https://prove2.me/theorems/8bd74bf0-2b0d-5da2-ae6a-5c7fd4ba4199
-- title:
--   Is Mono: one
-- statement:
--   The Is Mono construction uses the one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RestAssumptionsOfThreeInterfaces.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RestAssumptionsOfThreeInterfaces.lean#L17-L17

import Definitions.hex_22.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_LatticeLeSpanPsiImage
import Definitions.hex_4a.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ZeroOfMultideg
import Definitions.hex_da.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_PreDef
import Definitions.hex_d2.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestAssumptionsOfThreeInterfaces
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_dd.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_one
import Theorems.hex_3e.hex_7b.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {σ : Type} {K : Type} [CommRing K]

theorem Formalism.MainNotions.ColumnSystems.Pf.IsMono.one : IsMono (1 : MvPolynomial σ K) := by sorry

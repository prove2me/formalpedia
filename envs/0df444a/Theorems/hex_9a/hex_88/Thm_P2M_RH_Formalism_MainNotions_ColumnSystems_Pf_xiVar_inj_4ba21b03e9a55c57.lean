-- Prove2me | Theorems.hex_9a.hex_88.Thm_P2M_RH_Formalism_MainNotions_ColumnSystems_Pf_xiVar_inj_4ba21b03e9a55c57
-- name    : P2M_RH_Formalism_MainNotions_ColumnSystems_Pf_xiVar_inj_4ba21b03e9a55c57
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:09:01.953517+00:00
-- url     : https://prove2.me/theorems/9a889dd5-d617-5dec-97f6-e52d6cce08eb
-- title:
--   P2 M RH Formalism Main Notions Column Systems Pf xi Var inj 4ba21b03e9a55c57: P2 M RH Formalism Main Notions Column Systems Pf xi Var inj 4ba21b03e9a55c57
-- statement:
--   The P2 M RH Formalism Main Notions Column Systems Pf xi Var inj 4ba21b03e9a55c57 construction uses the P2 M RH Formalism Main Notions Column Systems Pf xi Var inj 4ba21b03e9a55c57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/LatticeLeSpanPsiImage.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/LatticeLeSpanPsiImage.lean#L54-L56

import Definitions.hex_6c.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColGen
import Definitions.hex_22.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_LatticeLeSpanPsiImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.PolBridge
variable {O : Type} [CommRing O] [IsDomain O]

theorem P2M_RH_Formalism_MainNotions_ColumnSystems_Pf_xiVar_inj_4ba21b03e9a55c57 (N r t : ℕ) : Function.Injective (xiVar N r t) := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«xiVar_inj» := P2M_RH_Formalism_MainNotions_ColumnSystems_Pf_xiVar_inj_4ba21b03e9a55c57

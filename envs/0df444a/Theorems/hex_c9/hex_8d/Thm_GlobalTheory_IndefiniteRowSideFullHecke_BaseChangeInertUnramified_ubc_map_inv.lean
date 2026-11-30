-- Prove2me | Theorems.hex_c9.hex_8d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BaseChangeInertUnramified_ubc_map_inv
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeInertUnramified.ubc_map_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:39:31.286735+00:00
-- url     : https://prove2.me/theorems/c98d5efd-9d74-573a-9d6e-d4741e3a44b4
-- title:
--   Base Change Inert Unramified: ubc map inv
-- statement:
--   The Base Change Inert Unramified construction uses the ubc map inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BaseChangeInertUnramified.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/BaseChangeInertUnramified.lean#L72-L74

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeInertUnramified
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N

theorem GlobalTheory.IndefiniteRowSideFullHecke.BaseChangeInertUnramified.ubc_map_inv (n : ℕ) (α : Multiset ℂ) : (ubc n α).map (·⁻¹) = ubc n α := by sorry

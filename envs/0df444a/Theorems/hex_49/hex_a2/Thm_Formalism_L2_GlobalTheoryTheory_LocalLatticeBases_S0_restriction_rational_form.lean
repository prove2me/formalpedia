-- Prove2me | Theorems.hex_49.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_restriction_rational_form
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.restriction_rational_form
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:09:18.181158+00:00
-- url     : https://prove2.me/theorems/49a263fa-ce70-5225-8b9f-65029688f9d7
-- title:
--   S0: restriction rational form
-- statement:
--   The S0 construction uses the restriction rational form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeRamifiedInducedPrimeField.lean#L547-L562
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/SlopeRamifiedInducedPrimeField.lean#L547-L562

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Definitions.hex_e9.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeRamifiedInducedPrimeField
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable {D : D7} {u : D.what₂.Word}
open Classical Formalism.L2.Forms

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.restriction_rational_form (Tf : Forms0 D u) (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u) (x : ((D.fm u).lat 0).V)
    (S : (D.mem u).C.cls 0 → Prop) :
    ∃ y, (D.fm u).emb 0 y = fun c => if S c then (D.fm u).emb 0 x c else 0 := by sorry

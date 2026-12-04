-- Prove2me | Theorems.hex_d5.hex_95.Thm_GlobalTheory_SiegelBand_absDetA_eq
-- name    : GlobalTheory.SiegelBand.absDetA_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:10:57.348464+00:00
-- url     : https://prove2.me/theorems/d595439f-d6bd-5019-abc4-f66a98c8bd28
-- title:
--   Siegel Band: abs Det A eq
-- statement:
--   The Siegel Band construction uses the abs Det A eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsCompactDetBandSiegelSet.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsCompactDetBandSiegelSet.lean#L45-L49

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_e2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompactDetBandSiegelSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped NumberField.AdeleRing
open scoped Pointwise
open GlobalTheory GlobalTheory.SiegelBand
open GroundTheory.Automorphic GroundTheory.Global GroundTheory.Global.IdeleGroup

theorem GlobalTheory.SiegelBand.absDetA_eq {E : Type} [Field E] [NumberField E] {a : ℕ} (g : GA E a) :
    absDetA g = (ideleModule E (AdelicGLn.det E a g) : ℝ) := by sorry

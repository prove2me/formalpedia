-- Prove2me | Theorems.hex_a0.hex_85.Thm_GlobalTheory_ConjLoc_proj_conjSP
-- name    : GlobalTheory.ConjLoc.proj_conjSP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:14:10.013416+00:00
-- url     : https://prove2.me/theorems/a085eef3-cdd4-5fb5-a7fe-816f7b79ca43
-- title:
--   Conj Loc: proj conj SP
-- statement:
--   The Conj Loc construction uses the proj conj SP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConjugateSplitPlaceUnitaryLocEqTransposeInv.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConjugateSplitPlaceUnitaryLocEqTransposeInv.lean#L12-L18

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Definitions.hex_21.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjSPV
import Definitions.hex_e7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjugateSplitPlaceUnitaryLocEqTransposeInv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.BlockType GlobalTheory.SplitWeil
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open TensorProduct
open GlobalTheory GlobalTheory.ConjLoc

theorem GlobalTheory.ConjLoc.proj_conjSP {L : Type} [Field L] [NumberField L] [IsCMField L] (s : SplitPlace L) (a : AL L) :
    (GlobalTheory.TypeTame.conjSP s).proj a = s.proj (conjAL L a) := by sorry

-- Prove2me | Theorems.hex_7d.hex_84.Thm_GlobalTheory_DefTransfer_Loc_parts_ext
-- name    : GlobalTheory.DefTransfer.Loc.parts_ext
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:48:12.154823+00:00
-- url     : https://prove2.me/theorems/7d849e9a-c933-5884-a3ef-59d118ee2541
-- title:
--   Loc: parts ext
-- statement:
--   The Loc construction uses the parts ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteUnitaryLocalPointsTransferIff.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteUnitaryLocalPointsTransferIff.lean#L25-L31

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_8d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryLocalPointsTransferIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Mult Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefTransfer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefTransfer GlobalTheory.DefTransfer.Loc
variable {D : D7}

theorem GlobalTheory.DefTransfer.Loc.parts_ext {a b : Formalism.L2.Theta.AE D} (h1 : infPart D a = infPart D b) (h2 : finPart D a = finPart D b) :
    a = b := by sorry

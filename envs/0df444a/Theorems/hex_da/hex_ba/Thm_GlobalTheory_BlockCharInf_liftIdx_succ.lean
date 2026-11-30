-- Prove2me | Theorems.hex_da.hex_ba.Thm_GlobalTheory_BlockCharInf_liftIdx_succ
-- name    : GlobalTheory.BlockCharInf.liftIdx_succ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:33:54.63599+00:00
-- url     : https://prove2.me/theorems/dababc46-dd2b-5bfd-a00d-fa87dd7351ee
-- title:
--   Block Char Inf: lift Idx succ
-- statement:
--   The Block Char Inf construction uses the lift Idx succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TotallyComplexHostE.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TotallyComplexHostE.lean#L35-L38

import Mathlib
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_e6.hex_71.Def_Formalism_LocalToGlobal_UnitaryNorms_CharShare
import Definitions.hex_00.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TotallyComplexHostE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
open GlobalTheory GlobalTheory.BlockCharInf
open Formalism.L2.Host Formalism.FrobeniusOrbits

theorem GlobalTheory.BlockCharInf.liftIdx_succ (D : D7) (i : D.nd.Loc) : (liftIdx D i).1 + 1 = D.nd.j i := by sorry

-- Prove2me | Theorems.hex_b6.hex_b6.Thm_P2M_GlobalTheory_AscFinInhab_upSum_add__9feed4fa874c
-- name    : P2M_GlobalTheory_AscFinInhab_upSum_add__9feed4fa874c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T22:01:17.560521+00:00
-- url     : https://prove2.me/theorems/b6b6200b-d0e6-5dc1-8060-9dd7e4223031
-- title:
--   P2 M Global Theory Asc Fin Inhab up Sum add  9feed4fa874c: P2 M Global Theory Asc Fin Inhab up Sum add  9feed4fa874c
-- statement:
--   The P2 M Global Theory Asc Fin Inhab up Sum add  9feed4fa874c construction uses the P2 M Global Theory Asc Fin Inhab up Sum add  9feed4fa874c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousReprSymm.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousReprSymm.lean#L20-L23

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_f9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousReprSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFinInhab
variable {D : D7}

theorem P2M_GlobalTheory_AscFinInhab_upSum_add__9feed4fa874c {ρ : ℕ} (A B : Mx D ρ ρ) : upSum (A + B) = upSum A + upSum B := by sorry

alias «GlobalTheory».«AscFinInhab».«upSum_add'» := P2M_GlobalTheory_AscFinInhab_upSum_add__9feed4fa874c

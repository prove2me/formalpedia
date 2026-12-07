-- Prove2me | Theorems.hex_bf.hex_89.Thm_P2M_GlobalTheory_FinPl_CoreProj_rat_mulVec_gen__8a24f790727f
-- name    : P2M_GlobalTheory_FinPl_CoreProj_rat_mulVec_gen__8a24f790727f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:53:42.826167+00:00
-- url     : https://prove2.me/theorems/bf897204-13f0-589c-9eb0-271af94a14fa
-- title:
--   P2 M Global Theory Fin Pl Core Proj rat mul Vec gen  8a24f790727f: P2 M Global Theory Fin Pl Core Proj rat mul Vec gen  8a24f790727f
-- statement:
--   The P2 M Global Theory Fin Pl Core Proj rat mul Vec gen  8a24f790727f construction uses the P2 M Global Theory Fin Pl Core Proj rat mul Vec gen  8a24f790727f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittCoreProjectionMemLatticeOfSplits.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittCoreProjectionMemLatticeOfSplits.lean#L17-L23

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_df.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittCoreProjectionMemLatticeOfSplits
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
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.CoreProj

theorem P2M_GlobalTheory_FinPl_CoreProj_rat_mulVec_gen__8a24f790727f {D : D7} {m n : ℕ} (M : Matrix (Fin m) (Fin n) D.host.E) (t : AF D.host.F) (x : Fin n → D.host.E) :
    rat M *ᵥ (fun l => t ⊗ₜ[D.host.F] (1 * x l)) = fun k => t ⊗ₜ[D.host.F] (1 * (M *ᵥ x) k) := by sorry

alias «GlobalTheory».«FinPl».«CoreProj».«rat_mulVec_gen'» := P2M_GlobalTheory_FinPl_CoreProj_rat_mulVec_gen__8a24f790727f

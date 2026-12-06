-- Prove2me | Theorems.hex_b5.hex_38.Thm_P2M_GlobalTheory_CompanionTheory_CtS_SatConv_esymm_cons_succ__13ebf9b5da48
-- name    : P2M_GlobalTheory_CompanionTheory_CtS_SatConv_esymm_cons_succ__13ebf9b5da48
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:25:57.121751+00:00
-- url     : https://prove2.me/theorems/b53838c2-c3f8-5a09-8f14-13913a011a22
-- title:
--   P2 M Global Theory Companion Theory Ct S Sat Conv esymm cons succ  13ebf9b5da48: P2 M Global Theory Companion Theory Ct S Sat Conv esymm cons succ  13ebf9b5da48
-- statement:
--   The P2 M Global Theory Companion Theory Ct S Sat Conv esymm cons succ  13ebf9b5da48 construction uses the P2 M Global Theory Companion Theory Ct S Sat Conv esymm cons succ  13ebf9b5da48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SatakeEigenvaluePairDecomposition.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SatakeEigenvaluePairDecomposition.lean#L16-L18

import Mathlib
import Definitions.hex_e7.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntZero
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_9b.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SatakeEigenvaluePairDecomposition
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS GlobalTheory.CompanionTheory.CtS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CtS GlobalTheory.CompanionTheory.CtS.SatConv

theorem P2M_GlobalTheory_CompanionTheory_CtS_SatConv_esymm_cons_succ__13ebf9b5da48 (a : ℂ) (s : Multiset ℂ) (n : ℕ) :
    (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by sorry

alias «GlobalTheory».«CompanionTheory».«CtS».«SatConv».«esymm_cons_succ'» := P2M_GlobalTheory_CompanionTheory_CtS_SatConv_esymm_cons_succ__13ebf9b5da48

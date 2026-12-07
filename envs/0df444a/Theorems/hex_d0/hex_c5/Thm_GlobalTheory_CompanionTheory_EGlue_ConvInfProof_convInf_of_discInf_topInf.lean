-- Prove2me | Theorems.hex_d0.hex_c5.Thm_GlobalTheory_CompanionTheory_EGlue_ConvInfProof_convInf_of_discInf_topInf
-- name    : GlobalTheory.CompanionTheory.EGlue.ConvInfProof.convInf_of_discInf_topInf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:16:54.360349+00:00
-- url     : https://prove2.me/theorems/d0c54550-1649-55cb-b0a0-cc94ae7782ad
-- title:
--   Conv Inf Proof: conv Inf of disc Inf top Inf
-- statement:
--   The Conv Inf Proof construction uses the conv Inf of disc Inf top Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConvergenceInfimum.lean#L22-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConvergenceInfimum.lean#L22-L39

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_c3.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceInfimum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory.CompanionTheory.EGlue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.ConvInfProof

theorem GlobalTheory.CompanionTheory.EGlue.ConvInfProof.convInf_of_discInf_topInf : DiscInf → TopInf → ConvInf := by sorry

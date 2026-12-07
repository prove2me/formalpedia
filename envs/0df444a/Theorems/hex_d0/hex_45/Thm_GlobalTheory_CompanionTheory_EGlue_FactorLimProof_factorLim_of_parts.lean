-- Prove2me | Theorems.hex_d0.hex_45.Thm_GlobalTheory_CompanionTheory_EGlue_FactorLimProof_factorLim_of_parts
-- name    : GlobalTheory.CompanionTheory.EGlue.FactorLimProof.factorLim_of_parts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:40:17.718614+00:00
-- url     : https://prove2.me/theorems/d045e804-fccc-5c07-b34b-7c571a87a23b
-- title:
--   Factor Lim Proof: factor Lim of parts
-- statement:
--   The Factor Lim Proof construction uses the factor Lim of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorLimit.lean#L16-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorLimit.lean#L16-L39

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_dc.hex_40.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultisetSeparation
import Definitions.hex_e6.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory.CompanionTheory.EGlue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.FactorLimProof

theorem GlobalTheory.CompanionTheory.EGlue.FactorLimProof.factorLim_of_parts : GlobalTheory.CompanionTheory.EGlue.ConvComp → GlobalTheory.CompanionTheory.EGlue.LimTrees → GlobalTheory.CompanionTheory.EGlue.LeafBound →
    GlobalTheory.CompanionTheory.EGlue.ConvInf → GlobalTheory.CompanionTheory.EGlue.InfOfEq → GlobalTheory.CompanionTheory.EGlue.CapEquiv → GlobalTheory.CompanionTheory.EGlue.MCloseFacts →
    GlobalTheory.CompanionTheory.EGlue.FactorLim := by sorry

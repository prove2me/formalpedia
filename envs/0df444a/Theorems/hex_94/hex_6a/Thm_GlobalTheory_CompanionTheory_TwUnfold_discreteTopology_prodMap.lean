-- Prove2me | Theorems.hex_94.hex_6a.Thm_GlobalTheory_CompanionTheory_TwUnfold_discreteTopology_prodMap
-- name    : GlobalTheory.CompanionTheory.TwUnfold.discreteTopology_prodMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T18:04:40.303322+00:00
-- url     : https://prove2.me/theorems/946ad602-5484-509c-89d7-a3650f693628
-- title:
--   Tw Unfold: discrete Topology prod Map
-- statement:
--   The Tw Unfold construction uses the discrete Topology prod Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiscreteTopologyProdMap.lean#L46-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiscreteTopologyProdMap.lean#L46-L61

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_39.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwConjOfIsTest
import Definitions.hex_44.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFundamentalDomainRangeProdMap
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
import Definitions.hex_50.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMahlerBound
import Definitions.hex_d8.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiscreteTopologyProdMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Function
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem GlobalTheory.CompanionTheory.TwUnfold.discreteTopology_prodMap : DiscreteTopology ((ratGL E a).prodMap (ratGL E b)).range := by sorry

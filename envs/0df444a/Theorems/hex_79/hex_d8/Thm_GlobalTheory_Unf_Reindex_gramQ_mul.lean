-- Prove2me | Theorems.hex_79.hex_d8.Thm_GlobalTheory_Unf_Reindex_gramQ_mul
-- name    : GlobalTheory.Unf.Reindex.gramQ_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T05:37:53.179594+00:00
-- url     : https://prove2.me/theorems/79d89aa0-e4d9-5df7-9b6d-f182896175e9
-- title:
--   Reindex: gram Q mul
-- statement:
--   The Reindex construction uses the gram Q mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OffBaseGramTermSumInvariantRationalFlagUnipotent.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OffBaseGramTermSumInvariantRationalFlagUnipotent.lean#L45-L47

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_98.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedThetaSeriesTermsLawsUnipotentRationalStatement
import Definitions.hex_e8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceCmHostAdeles
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OffBaseGramTermSumInvariantRationalFlagUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.Reindex
variable {D : D7}

theorem GlobalTheory.Unf.Reindex.gramQ_mul (W : HSp D) {ρ : ℕ} (x : Matrix (Fin W.rank) (Fin ρ) D.host.E) (u₀ : Matrix (Fin ρ) (Fin ρ) D.host.E) :
    gramQ W (x * u₀) = u₀ᴴ * gramQ W x * u₀ := by sorry

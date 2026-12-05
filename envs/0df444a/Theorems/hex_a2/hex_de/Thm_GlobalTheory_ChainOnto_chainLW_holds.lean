-- Prove2me | Theorems.hex_a2.hex_de.Thm_GlobalTheory_ChainOnto_chainLW_holds
-- name    : GlobalTheory.ChainOnto.chainLW_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:18:32.006455+00:00
-- url     : https://prove2.me/theorems/a2de9cf2-9a24-5cd9-9d17-9dcb5cf4c36e
-- title:
--   Chain Onto: chain LW holds
-- statement:
--   The Chain Onto construction uses the chain LW holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainLValuesNonvanishing.lean#L51-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainLValuesNonvanishing.lean#L51-L117

import Mathlib
import Definitions.hex_72.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ParBoundW
import Definitions.hex_eb.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainCharQuotientLFunctionEntireNeZeroStatement
import Definitions.hex_0d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaLiftChainHeckeParameterTwistNextTargetCharStatement
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainLValuesNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.ChainOnto.chainLW_holds : ∀ D : D7, ChainLW D := by sorry

-- Prove2me | Theorems.hex_96.hex_10.Thm_GlobalTheory_JacClosed_isClosed_uniOnX
-- name    : GlobalTheory.JacClosed.isClosed_uniOnX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T20:49:47.427478+00:00
-- url     : https://prove2.me/theorems/96109c64-994c-5d6c-b7a3-249b59622ac3
-- title:
--   Jac Closed: is Closed uni On X
-- statement:
--   The Jac Closed construction uses the is Closed uni On X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/T2SpaceCmHostAdeles.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/T2SpaceCmHostAdeles.lean#L23-L37

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_e8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceCmHostAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.JacClosed
open GlobalTheory.MixModel.HypDec
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ}

theorem GlobalTheory.JacClosed.isClosed_uniOnX (d : HypDec S S₀ ρ) : IsClosed (uniOnX d) := by sorry

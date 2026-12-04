-- Prove2me | Theorems.hex_65.hex_1a.Thm_GlobalTheory_Chain_RealIt_GlueProof_rai_ins
-- name    : GlobalTheory.Chain.RealIt.GlueProof.rai_ins
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:19:59.285485+00:00
-- url     : https://prove2.me/theorems/651a86b0-3da3-5d2b-a0cc-9d6da81c439e
-- title:
--   Glue Proof: rai ins
-- statement:
--   The Glue Proof construction uses the rai ins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GluingLawHolds.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GluingLawHolds.lean#L76-L83

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_f9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MonomialMemRangeGlue
import Definitions.hex_9c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluingLawHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealIt.GlueProof
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {a b : ℕ}

theorem GlobalTheory.Chain.RealIt.GlueProof.rai_ins (τ : D.what₂.Tau) (P : D.what₂.Tau → LPol b a) (ε : Fin a → Bool) (ε' : Fin b → Bool)
    (i : Fin b) (j : Fin a) (p : LPol b a) : raiO τ ε ε' i j (ins τ P p) = ins τ P (rai ε ε' i j p) := by sorry

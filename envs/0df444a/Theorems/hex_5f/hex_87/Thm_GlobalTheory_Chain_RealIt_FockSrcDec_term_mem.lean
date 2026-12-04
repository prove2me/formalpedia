-- Prove2me | Theorems.hex_5f.hex_87.Thm_GlobalTheory_Chain_RealIt_FockSrcDec_term_mem
-- name    : GlobalTheory.Chain.RealIt.FockSrcDec.term_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:55:40.263425+00:00
-- url     : https://prove2.me/theorems/5f87809a-db4a-5808-bc1e-4f751d6bb78c
-- title:
--   Fock Src Dec: term mem
-- statement:
--   The Fock Src Dec construction uses the term mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockSourceGlActionEqQuadraticAddNonRaising.lean#L69-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockSourceGlActionEqQuadraticAddNonRaising.lean#L69-L88

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_3f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSourceGlActionEqQuadraticAddNonRaising
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealIt.FockSrcDec
open GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {D : D7} {a b : ℕ} (τ : D.what₂.Tau) (ε : Fin a → Bool) (ε' : Fin b → Bool)

theorem GlobalTheory.Chain.RealIt.FockSrcDec.term_mem (i : Fin b) (j k : Fin a) :
    raiO τ ε ε' i j * lowO τ ε ε' i k - LinearMap.mulLeft ℂ (quad τ ε ε' i j k) ∈ nonRaising (FVar D b a) := by sorry

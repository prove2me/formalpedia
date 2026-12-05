-- Prove2me | Theorems.hex_c3.hex_ba.Thm_GlobalTheory_SgnFun_foldr_rderC_sgn_true
-- name    : GlobalTheory.SgnFun.foldr_rderC_sgn_true
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:52:25.007707+00:00
-- url     : https://prove2.me/theorems/c3bae079-3e52-50db-bd7c-093f19a95c30
-- title:
--   Sgn Fun: foldr rder C sgn true
-- statement:
--   The Sgn Fun construction uses the foldr rder C sgn true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AutomorphicCuspFormsHermitianSpaceSignTwist.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AutomorphicCuspFormsHermitianSpaceSignTwist.lean#L57-L64

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_ea.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.SgnFun
variable {D : D7}
variable {θ : InfFam D} {V : HSp D}

theorem GlobalTheory.SgnFun.foldr_rderC_sgn_true (hL : SgnLaw θ true V) (τ : D.what₂.Tau) :
    ∀ (n : ℕ) (Zs : Fin n → Matrix (Fin V.rank) (Fin V.rank) ℂ) (f : GA D V → ℂ),
      (List.ofFn fun a => RderC θ (sgn true V) τ (Zs a)).foldr (fun F acc => F acc) (fun g => f (ofSgn true V g)) =
        fun g => (List.ofFn fun a => RderC θ V τ (Zs a)).foldr (fun F acc => F acc) f (ofSgn true V g)
  := by sorry

-- Prove2me | Theorems.hex_b5.hex_c6.Thm_GlobalTheory_AdjDatumMove_omegaQ_mul
-- name    : GlobalTheory.AdjDatumMove.omegaQ_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:04:39.187715+00:00
-- url     : https://prove2.me/theorems/b5c6870c-aa7b-55a8-883a-35071b1c8090
-- title:
--   Adj Datum Move: omega Q mul
-- statement:
--   The Adj Datum Move construction uses the omega Q mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L155-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L155-L193

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdjDatumMove
variable {D : D7}

theorem GlobalTheory.AdjDatumMove.omegaQ_mul {n r : ℕ} (hr : r ≤ n) (Q : Finset (Pl D.host.E)) (ξ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ)
    (G : ∀ PP : Pl D.host.E, GL (Fin n) (kP PP))
    (H : ∀ PP : Pl D.host.E, GL (Fin r) (kP PP)) (hG : ∀ PP ∈ Q, G PP ∈ blockTri (blk2 r))
    (u : ∀ PP : Pl D.host.E, Matrix (Fin n) (Fin r) (kP PP)) :
    omegaQ Q r ξ (-1) (fun PP => (G PP).val * u PP * ((H PP)⁻¹).val) =
      (∏ PP ∈ Q, (((ξ PP (Matrix.GeneralLinearGroup.det (upperLeftBlock hr (G PP))))⁻¹ *
        ξ PP (Matrix.GeneralLinearGroup.det (H PP)) : ℂˣ) : ℂ)) * omegaQ Q r ξ (-1) u := by sorry

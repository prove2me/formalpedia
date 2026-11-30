-- Prove2me | Theorems.hex_63.hex_cb.Thm_GlobalTheory_WeilCorr_move_fwd
-- name    : GlobalTheory.WeilCorr.move_fwd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:23:30.407223+00:00
-- url     : https://prove2.me/theorems/63cb06b5-24d9-5cd1-8012-312606a6c8f7
-- title:
--   Weil Corr: move fwd
-- statement:
--   The Weil Corr construction uses the move fwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsThetaLatticeCorrespondenceWeilOperator.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsThetaLatticeCorrespondenceWeilOperator.lean#L102-L110

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_0c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorConjHeisenbergMovedLattice
import Definitions.hex_09.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRationalPointOfMemMovedThetaLattice
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_b3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsThetaLatticeCorrespondenceWeilOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.WeilCorr
open GlobalTheory.NormSum.MovedTheta
variable {D : D7} {N N' : ℕ}

theorem GlobalTheory.WeilCorr.move_fwd (g h : GL (Fin N) (AE D)) (g' h' : GL (Fin N') (AE D)) (z : Matrix (Fin N') (Fin N) D.host.E) :
    (((g' * h')⁻¹ : GL (Fin N') (AE D)) : Matrix (Fin N') (Fin N') (AE D)) *
      ((g' : Matrix (Fin N') (Fin N') (AE D)) * z.map (inc D) *
        ((g⁻¹ : GL (Fin N) (AE D)) : Matrix (Fin N) (Fin N) (AE D))) *
      ((g * h : GL (Fin N) (AE D)) : Matrix (Fin N) (Fin N) (AE D)) = mv h h' z := by sorry

-- Prove2me | Theorems.hex_5e.hex_fd.Thm_GlobalTheory_IrrAdm_isIrrAdm_of_irred
-- name    : GlobalTheory.IrrAdm.isIrrAdm_of_irred
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:58:14.822607+00:00
-- url     : https://prove2.me/theorems/5efd5ca7-63ab-5135-bd3b-058f62a713b8
-- title:
--   Irr Adm: is Irr Adm of irred
-- statement:
--   The Irr Adm construction uses the is Irr Adm of irred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryIrreducibleIsAdmissible.lean#L9-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryIrreducibleIsAdmissible.lean#L9-L40

import Mathlib
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_28.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IrreducibleKStableFiniteSubspaceStatement
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MaxCompactIrreducibleHasHighestWeightAndIsoStatement
import Definitions.hex_bf.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIrreducibleIsAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S
open GlobalTheory GlobalTheory.IrrAdm

theorem GlobalTheory.IrrAdm.isIrrAdm_of_irred : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)),
    IsURepOn (UJset ε) π → IsIrredOn (UJset ε) π → GlobalTheory.RealInd.IsIrrAdm ε π := by sorry

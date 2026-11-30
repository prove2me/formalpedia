-- Prove2me | Theorems.hex_8b.hex_64.Thm_GlobalTheory_BZSeg_Cusp_isGenericFor_of_isCuspidal_direct
-- name    : GlobalTheory.BZSeg.Cusp.isGenericFor_of_isCuspidal_direct
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:23:23.154135+00:00
-- url     : https://prove2.me/theorems/8b643554-0991-5dc9-8b65-2493a0e4859b
-- title:
--   Cusp: is Generic For of is Cuspidal direct
-- statement:
--   The Cusp construction uses the is Generic For of is Cuspidal direct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/CuspidalGenericity/Direct.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/CuspidalGenericity/Direct.lean#L7-L13

import Mathlib
import Definitions.hex_fc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative
import Definitions.hex_77.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsGeneric
import Definitions.hex_9b.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_CuspidalGenericity_Direct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir

theorem GlobalTheory.BZSeg.Cusp.isGenericFor_of_isCuspidal_direct :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (N : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GL (Fin (N + 1)) k) V), IsCuspidal π → Nontrivial V → IsGenericFor ψ π := by sorry

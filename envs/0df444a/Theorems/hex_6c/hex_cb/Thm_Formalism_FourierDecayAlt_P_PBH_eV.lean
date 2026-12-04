-- Prove2me | Theorems.hex_6c.hex_cb.Thm_Formalism_FourierDecayAlt_P_PBH_eV
-- name    : Formalism.FourierDecayAlt.P.PBH.eV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:05:10.334204+00:00
-- url     : https://prove2.me/theorems/6ccba307-5272-5108-a853-05855652c5ea
-- title:
--   PBH: e V
-- statement:
--   The PBH construction uses the e V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L43-L47

import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.eV {n ρ' : ℕ} (p : Fin (2 * (n + ρ') + k + 1)) (hp : n ≤ p.val) (hp' : p.val < n + (2 * ρ' + k + 1)) :
    U.eB k n ρ' (Sum.inl (Sum.inr ⟨p.val - n, by omega⟩)) = p := by sorry

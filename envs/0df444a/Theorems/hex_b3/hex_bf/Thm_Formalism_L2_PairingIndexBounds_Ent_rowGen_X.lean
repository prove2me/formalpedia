-- Prove2me | Theorems.hex_b3.hex_bf.Thm_Formalism_L2_PairingIndexBounds_Ent_rowGen_X
-- name    : Formalism.L2.PairingIndexBounds.Ent.rowGen_X
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:22:53.454088+00:00
-- url     : https://prove2.me/theorems/b3bf2d6e-14ef-584d-bd9e-fc74cb7bd9a7
-- title:
--   Ent: row Gen X
-- statement:
--   The Ent construction uses the row Gen X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L464-L466
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L464-L466

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
import Theorems.hex_e3.hex_51.Thm_Formalism_GradedWeylDivisibility_rowGen_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {R : Type} [CommRing R] {n : ℕ}

theorem Formalism.L2.PairingIndexBounds.Ent.rowGen_X (a b : Fin n) (v : Fin n × Fin n) :
    rowGen R a b (X v) = Polynomial.C (X v) + (if v.1 = b then Polynomial.X * Polynomial.C (X (a, v.2)) else 0) := by sorry

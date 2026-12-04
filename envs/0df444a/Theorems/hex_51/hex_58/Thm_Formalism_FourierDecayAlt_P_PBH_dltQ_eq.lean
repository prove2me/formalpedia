-- Prove2me | Theorems.hex_51.hex_58.Thm_Formalism_FourierDecayAlt_P_PBH_dltQ_eq
-- name    : Formalism.FourierDecayAlt.P.PBH.dltQ_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:05:10.331165+00:00
-- url     : https://prove2.me/theorems/51580aec-4d92-58c7-a969-37b63a306da5
-- title:
--   PBH: dlt Q eq
-- statement:
--   The PBH construction uses the dlt Q eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OuterProductMatrix.lean#L396-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OuterProductMatrix.lean#L396-L398

import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
import Definitions.hex_54.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterProductMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.dltQ_eq (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) :
    dltQ (((cb x, cy y), dy y) : Bq k j ρ) (cm x) (ct x) = dlt x y := by sorry

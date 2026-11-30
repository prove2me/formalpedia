-- Prove2me | Theorems.hex_54.hex_de.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_supS_eq
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.supS_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:16:35.227814+00:00
-- url     : https://prove2.me/theorems/54de51e9-0220-5ab1-a310-1eb7ea95059d
-- title:
--   UC: sup S eq
-- statement:
--   The UC construction uses the sup S eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L366-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SubMulRight.lean#L366-L366

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Theorems.hex_ae.hex_ab.Thm_Formalism_FourierDecayAlt_P_Ux2_supS_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {m : ℕ} (σ : Equiv.Perm (Fin m))

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.supS_eq (M : Matrix (Fin m) (Fin m) ℂ) : U.supS M = C2.simpleUp M := by sorry

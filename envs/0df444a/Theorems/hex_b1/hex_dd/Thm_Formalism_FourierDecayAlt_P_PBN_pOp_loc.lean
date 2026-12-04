-- Prove2me | Theorems.hex_b1.hex_dd.Thm_Formalism_FourierDecayAlt_P_PBN_pOp_loc
-- name    : Formalism.FourierDecayAlt.P.PBN.pOp_loc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:53:48.3356+00:00
-- url     : https://prove2.me/theorems/b1dd71d5-de20-5897-931e-308af21e3ef4
-- title:
--   PBN: p Op loc
-- statement:
--   The PBN construction uses the p Op loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadialSideRaising.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadialSideRaising.lean#L135-L138

import Definitions.hex_34.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadAATopOfParts
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_55.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialSideRaising
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  {π : Q.Mx k r → (Wp →L[ℂ] Wp)} {π' : Q.Mx k r → (Wq →L[ℂ] Wq)}

theorem Formalism.FourierDecayAlt.P.PBN.pOp_loc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (l : Fin r) {f₁ f₂ : (Fin r → ℂ) → E}
    {c : Fin r → ℂ} (hc : c ∈ OmX r) (h : ∀ c' ∈ OmX r, f₁ c' = f₂ c') : pOp l f₁ c = pOp l f₂ c := by sorry

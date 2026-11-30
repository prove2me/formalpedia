-- Prove2me | Theorems.hex_a7.hex_6a.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_gaussAdm_scale
-- name    : Formalism.FourierDecayAlt.P.A6x7.Hess.gaussAdm_scale
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:52:44.138721+00:00
-- url     : https://prove2.me/theorems/a76a05c8-a103-44ba-a030-a573dc5e8117
-- title:
--   Hess: gauss Adm scale
-- statement:
--   The Hess construction uses the gauss Adm scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GaussIndexIndependentOfChoice.lean#L315-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GaussIndexIndependentOfChoice.lean#L315-L340

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_f7.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralLatticeRefinementIdentity
import Definitions.hex_85.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaussIndexIndependentOfChoice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6 Filter Topology
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6
open scoped ComplexConjugate
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6 Filter Topology
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.A6x7 Formalism.FourierDecayAlt.P.A6x7.Hess
variable {K : Type} [CommRing K]

theorem Formalism.FourierDecayAlt.P.A6x7.Hess.gaussAdm_scale (ψ : AddChar K ℂ) (L : AddSubgroup K) (m : ℕ) (a b : Kˣ)
    (hdet : IsUnit (hessM m a).det) (h : GaussAdm ψ L (hessM m a)) :
    GaussAdm ψ (mulLat (b : K) L) (hessM m (a * b ^ 2)) := by sorry

-- Prove2me | Theorems.hex_91.hex_56.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_PpG_gq
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.PpG_gq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:17.891375+00:00
-- url     : https://prove2.me/theorems/915693f8-7440-5b37-b740-0235537de596
-- title:
--   Geom: Pp G gq
-- statement:
--   The Geom construction uses the Pp G gq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomAtGq.lean#L170-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomAtGq.lean#L170-L181

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Matrix Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.PpG_gq {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') {c : Fin r → ℂ}
    (hc : ∀ a, c a ≠ 0) (μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (ζ : ℂ)
    (h : (μsec ζ)ᴴ * Hb k * μsec ζ = Hb k) (v : Fin (2 * r + k + 1) → ℂ) :
    PpG z z' (bigCell k r c (μsec ζ)) *ᵥ v =
      prW k r z' v - herm (Hpk k r) (prW k r z' v) (nu0' k r z z' μsec ζ) • nu0' k r z z' μsec ζ := by sorry

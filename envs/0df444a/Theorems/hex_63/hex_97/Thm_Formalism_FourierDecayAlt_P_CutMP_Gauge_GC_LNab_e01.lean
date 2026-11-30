-- Prove2me | Theorems.hex_63.hex_97.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_e01
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab.e01
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:12:35.553458+00:00
-- url     : https://prove2.me/theorems/6397a881-dafa-5a99-b1ab-eae194ab3faf
-- title:
--   LNab: e01
-- statement:
--   The LNab construction uses the e01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/XepolNatDegree.lean#L160-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/XepolNatDegree.lean#L160-L191

import Definitions.hex_dc.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadDZKapLeft
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_2a.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XepolNatDegree
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab.e01 (d : Q.NFData P A) (hR : d.Rel) (ρ : M.Ty P) (Y : ℂ) :
    d.κ (dl ρ) * d.QQ Y 0 1 =
      (xpol P ρ).eval Y • (-(d.L.GG * d.κ (dl ρ) * d.L.nabs)) +
      ((xpol P ρ) * (X - C (1 / 2 : ℂ))).eval Y • (-(d.κ (dl ρ) * d.L.ζ)) +
      ∑ l ∈ Finset.Icc 1 (P.k - 1), (xepol P l ρ).eval Y • (d.κ (dl ρ) * star (d.SS l)) := by sorry

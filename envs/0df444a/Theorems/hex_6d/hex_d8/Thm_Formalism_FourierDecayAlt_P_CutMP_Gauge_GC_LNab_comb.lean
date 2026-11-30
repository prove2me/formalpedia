-- Prove2me | Theorems.hex_6d.hex_d8.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_LNab_comb
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab.comb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:13:50.89614+00:00
-- url     : https://prove2.me/theorems/6dd83bd4-a851-5d8e-a9ff-d8efb9843c92
-- title:
--   LNab: comb
-- statement:
--   The LNab construction uses the comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/XepolNatDegree.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/XepolNatDegree.lean#L109-L114

import Definitions.hex_dc.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadDZKapLeft
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_2a.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XepolNatDegree
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab.comb {k : ℕ} {lam : Fin (k + 1) → ℂ}
    (hlam : ∀ p : ℂ[X], p.natDegree ≤ k → ∑ j : Fin (k + 1), lam j * p.eval ((j : ℕ) : ℂ) = p.coeff (k - 1))
    (p : ℂ[X]) (hp : p.natDegree ≤ k) (O : A) :
    ∑ j : Fin (k + 1), lam j • (p.eval ((j : ℕ) : ℂ) • O) = p.coeff (k - 1) • O := by sorry

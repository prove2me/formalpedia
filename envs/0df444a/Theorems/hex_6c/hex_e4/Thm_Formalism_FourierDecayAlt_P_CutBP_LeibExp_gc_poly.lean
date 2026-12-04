-- Prove2me | Theorems.hex_6c.hex_e4.Thm_Formalism_FourierDecayAlt_P_CutBP_LeibExp_gc_poly
-- name    : Formalism.FourierDecayAlt.P.CutBP.LeibExp.gc_poly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:56:36.992483+00:00
-- url     : https://prove2.me/theorems/6ce4be07-e2e7-594b-b728-9245298504ea
-- title:
--   Leib Exp: gc poly
-- statement:
--   The Leib Exp construction uses the gc poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFLeibExp.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFLeibExp.lean#L18-L21

import Definitions.hex_d1.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeib
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_fc.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LeibExp
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutBP.LeibExp.gc_poly (z z' : Fin (2 * r + k + 1) → ℂ) : ListSumSplittings.PolyClass (2 * r + 2) (Gc (k := k) (r := r) z z') := by sorry

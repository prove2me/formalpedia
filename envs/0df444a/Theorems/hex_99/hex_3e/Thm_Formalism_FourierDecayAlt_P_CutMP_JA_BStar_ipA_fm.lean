-- Prove2me | Theorems.hex_99.hex_3e.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_ipA_fm
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.BStar.ipA_fm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:09.635962+00:00
-- url     : https://prove2.me/theorems/993efe09-e52b-599f-b72f-e1cd7ebdea83
-- title:
--   BStar: ip A fm
-- statement:
--   The BStar construction uses the ip A fm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L168-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJABStar.lean#L168-L223

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.CutMP.JA.BStar.ipA_fm {b : A P (DQ P)} (hb : FM P b) {ε : ℝ} (U V : M.Ty P → SmQ P.r P.TT)
    (hU0 : ∀ π q, Gq P q < ε → evQ P (U π) q = 0)
    (hU : ∀ π, IntegrableOn (fun q => ‖evQ P (U π) q‖ ^ 2) {q | ε ≤ Gq P q} (mu0 P.r P.TT))
    (hV : ∀ π, IntegrableOn (fun q => ‖evQ P (V π) q‖ ^ 2) {q | ε ≤ Gq P q} (mu0 P.r P.TT)) :
    ipA P U (actA P b V) = ipA P (actA P (star b) U) V := by sorry

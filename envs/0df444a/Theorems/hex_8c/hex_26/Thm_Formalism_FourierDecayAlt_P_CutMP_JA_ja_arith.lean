-- Prove2me | Theorems.hex_8c.hex_26.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_ja_arith
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.ja_arith
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:25:35.414864+00:00
-- url     : https://prove2.me/theorems/8c26555f-a660-5060-b8d2-ff6b4d6eda8f
-- title:
--   JA: ja arith
-- statement:
--   The JA construction uses the ja arith property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAAsm.lean#L227-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAAsm.lean#L227-L315

import Definitions.hex_a0.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQ
import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Definitions.hex_6a.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP Classical
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.JA.ja_arith (Cj Cl Cgr Sg R n N A AB : ℝ) (hCj : 0 ≤ Cj) (hSg : 0 ≤ Sg) (hR : 0 ≤ R) (hn : 1 ≤ n) (hN : 0 ≤ N)
    (hAB : AB ≤ 2 * n * (R + 1) + 1)
    (hA : 200 * (1 + |Cl| + |Cgr|) * (1 + Cj) * (1 + Sg) * ((R + 1) ^ 4 * (N * n ^ 2 + n ^ 3)) ≤ A) :
    Cl * (R + 1) * n ^ 2 + 6 * R * (Cj * n) + Cj * (R + 1) * n + 2 * (Sg * (R + 1)) * (Cj * n + 1) ≤
        A - (2 * N + 2) * (Cj * (R + 1) * n + 2 * (Sg * (R + 1)) * (Cj * n)) ∧
      AB + Cgr * (R + 1) * n ^ 2 + 6 * R * (Cj * n + 5) + Cj * (R + 1) * n + 2 * (Sg * (R + 1)) * (Cj * n + 5) ≤
        A - (2 * N + 2) * (Cj * (R + 1) * n + 2 * (Sg * (R + 1)) * (Cj * n)) ∧
      Cl * (R + 1) ^ 2 * n + 5 * (Sg * (R + 1)) ≤
        A - (2 * N + 2) * (Cj * (R + 1) * n + 2 * (Sg * (R + 1)) * (Cj * n)) := by sorry

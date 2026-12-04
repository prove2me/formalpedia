-- Prove2me | Theorems.hex_7b.hex_63.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_hpk_mulVec
-- name    : Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.hpk_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:15:11.13248+00:00
-- url     : https://prove2.me/theorems/7b63f745-e7e7-5e67-a725-8b3385857d07
-- title:
--   Sym: hpk mul Vec
-- statement:
--   The Sym construction uses the hpk mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermZeroRight.lean#L11-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermZeroRight.lean#L11-L39

import Definitions.hex_9a.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymDefs
import Definitions.hex_cf.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermZeroRight
import Theorems.hex_87.hex_e7.Thm_Formalism_FourierDecayAlt_P_B2x6_hpk_mulVec
import Theorems.hex_1a.hex_84.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hpk_mulVec
import Theorems.hex_7f.hex_3e.Thm_PI_StabPairsW_hpk_mulVec
import Theorems.hex_e7.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_hpk_mulVec
import Theorems.hex_b8.hex_b4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hpk_mulVec
import Theorems.hex_74.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hpk_mulVec
import Theorems.hex_fd.hex_58.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_HermitianLiftIdentities_hpk_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.hpk_mulVec (x : Fin (2 * r + k + 1) → ℂ) (i : Fin (2 * r + k + 1)) :
    (Hpk k r *ᵥ x) i = if i.val < r ∨ r + k < i.val then x ⟨2 * r + k - i.val, by omega⟩
      else if i.val = r + k then -x i else x i := by sorry

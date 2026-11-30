-- Prove2me | Theorems.hex_b8.hex_4e.Thm_Formalism_MainNotions_ZetaProductPairs_InChain_isTypeDv
-- name    : Formalism.MainNotions.ZetaProductPairs.InChain.isTypeDv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:56:45.993143+00:00
-- url     : https://prove2.me/theorems/b84e3cf8-a2e3-563b-9f30-fce5271036ba
-- title:
--   In Chain: is Type Dv
-- statement:
--   The In Chain construction uses the is Type Dv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ZetaProductPairs.lean#L466-L475
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ZetaProductPairs.lean#L466-L475

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_82.hex_ea.Def_Formalism_DoubleCosetMeasures_StatementV
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ZetaProductPairs
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : ThetaX D}

theorem Formalism.MainNotions.ZetaProductPairs.InChain.isTypeDv {T : ThetaX D}
    (h1 : ∀ μ j, j < D.R.m → ∀ (Φ : T.Sch (D.sp.Y (j + 1)) (D.sp.Y j)) (F : T.cusp (D.sp.Y (j + 1))),
      IsTypeDv T (j + 1) (F : T.AF (D.sp.Y (j + 1))) →
      T.th _ _ (T.carY μ (j + 1) (j + 1)) (T.carY μ (j + 1) j) Φ F ∈ T.cusp (D.sp.Y j) →
      IsTypeDv T j (T.th _ _ (T.carY μ (j + 1) (j + 1)) (T.carY μ (j + 1) j) Φ F))
    {μ : D.what₂.Tup} {j : ℕ} {G : T.AF (D.sp.Y j)} (hG : InChain T μ j G) :
    G ∈ T.cusp (D.sp.Y j) → IsTypeDv T j G := by sorry

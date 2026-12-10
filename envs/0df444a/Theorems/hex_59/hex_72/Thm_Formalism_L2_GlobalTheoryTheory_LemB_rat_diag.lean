-- Prove2me | Theorems.hex_59.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_LemB_rat_diag
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.rat_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T06:34:40.939782+00:00
-- url     : https://prove2.me/theorems/59721ee1-7f04-5535-8484-70c58e4c2ed8
-- title:
--   Lem B: rat diag
-- statement:
--   The Lem B construction uses the rat diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/RatStab.lean#L47-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/RatStab.lean#L47-L75

import Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_IntSpanLeRat
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Definitions.hex_71.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_RatStab
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable (D : D7) {N : ℕ} (ν : Fin N → ℕ) (hν : Antitone ν)
include hν

theorem Formalism.L2.GlobalTheoryTheory.LemB.rat_diag (e : Fin N → ℂ) (he : ∀ j, e j ∈ ratO D) (he0 : ∀ j, e j ≠ 0) (q : MvPolynomial (Fin N × Fin N) ℂ)
    (hq : q ∈ bwA_span (ratO D) le_rfl ν) :
    Formalism.GradedWeylDivisibility.rowAct ℂ (Matrix.diagonal e) q ∈ bwA_span (ratO D) le_rfl ν := by sorry

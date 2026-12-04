-- Prove2me | Theorems.hex_b1.hex_ae.Thm_GlobalTheory_PerRed_petersson_eq_sum_restrict
-- name    : GlobalTheory.PerRed.petersson_eq_sum_restrict
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:49:59.566667+00:00
-- url     : https://prove2.me/theorems/b1ae927e-18ac-53da-89f3-54136a29f750
-- title:
--   Per Red: petersson eq sum restrict
-- statement:
--   The Per Red construction uses the petersson eq sum restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdmissiblePeriodZeroOfClassPeriodDecompositionAl.lean#L88-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdmissiblePeriodZeroOfClassPeriodDecompositionAl.lean#L88-L123

import Mathlib
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_76.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrRep
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_fb.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGuard
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_8f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissiblePeriodZeroOfClassPeriodDecompositionAl
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PerRed
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.L2.Forms Matrix NumberField
open scoped BigOperators
attribute [local instance] MemberForms.clsPFin
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}

theorem GlobalTheory.PerRed.petersson_eq_sum_restrict (T : FormsTiedSym D u Ch chOf) (a b : (D.mem u).P.Wrow) (ha : a ∈ (D.fm u).ptC)
    (hb : b ∈ (D.fm u).ptC) :
    (D.fm u).ipP a b = ∑ c, (D.fm u).ipP (Formalism.MainNotions.RT.PeriodPointConditions.resC T c a) (Formalism.MainNotions.RT.PeriodPointConditions.resC T c b) := by sorry

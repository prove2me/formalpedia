-- Prove2me | Theorems.hex_b0.hex_71.Thm_P2M_Formalism_MainNotions_S_Pv_Mom_momF__of_schur_at_7ce34575fb80
-- name    : P2M_Formalism_MainNotions_S_Pv_Mom_momF__of_schur_at_7ce34575fb80
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:45:22.078162+00:00
-- url     : https://prove2.me/theorems/b07142ad-f9ae-5169-bc74-e5451c162211
-- title:
--   P2 M Formalism Main Notions S Pv Mom mom F  of schur at 7ce34575fb80: P2 M Formalism Main Notions S Pv Mom mom F  of schur at 7ce34575fb80
-- statement:
--   The P2 M Formalism Main Notions S Pv Mom mom F  of schur at 7ce34575fb80 construction uses the P2 M Formalism Main Notions S Pv Mom mom F  of schur at 7ce34575fb80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomFinal.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/MomFinal.lean#L44-L48

import Definitions.hex_ce.hex_f1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomMain
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_b7.hex_3c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotInv
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_d2.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_MomFinal
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.Mom
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cg cb Cu cT CT C0 : ℝ)

theorem P2M_Formalism_MainNotions_S_Pv_Mom_momF__of_schur_at_7ce34575fb80 (hBS : BesselSchurF' Fm Cg cb Cu cT CT C0)
    (hM1 : ∀ Cn, Formalism.MainNotions.S.OwnEv Fm fun C' Cl x i => LowKOneAt (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Cn)
    (hSm : Formalism.MainNotions.LowestKTypeMultiplicity.KFinSmooth) : MomF' Fm Cg cb Cu cT CT C0 := by sorry

alias «Formalism».«MainNotions».«S».«Pv».«Mom».«momF'_of_schur_at» := P2M_Formalism_MainNotions_S_Pv_Mom_momF__of_schur_at_7ce34575fb80

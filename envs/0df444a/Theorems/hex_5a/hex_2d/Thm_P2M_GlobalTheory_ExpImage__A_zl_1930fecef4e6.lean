-- Prove2me | Theorems.hex_5a.hex_2d.Thm_P2M_GlobalTheory_ExpImage__A_zl_1930fecef4e6
-- name    : P2M_GlobalTheory_ExpImage__A_zl_1930fecef4e6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:34:09.495005+00:00
-- url     : https://prove2.me/theorems/5a2d2e77-79c5-54e4-b83d-e465ce5d0929
-- title:
--   P2 M Global Theory Exp Image  A zl 1930fecef4e6: P2 M Global Theory Exp Image  A zl 1930fecef4e6
-- statement:
--   The P2 M Global Theory Exp Image  A zl 1930fecef4e6 construction uses the P2 M Global Theory Exp Image  A zl 1930fecef4e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowMulMemLatIff.lean#L149-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowMulMemLatIff.lean#L149-L153

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpImage
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)

theorem P2M_GlobalTheory_ExpImage__A_zl_1930fecef4e6 (T : LocTied l P AI) (z : ℤ_[l]) :
    AI.ιA (algebraMap ℤ_[l] (Ainf l) z) = algebraMap ℚ_[l] P.R.B (z : ℚ_[l]) := by sorry

alias «GlobalTheory».«ExpImage».«ιA_zl» := P2M_GlobalTheory_ExpImage__A_zl_1930fecef4e6

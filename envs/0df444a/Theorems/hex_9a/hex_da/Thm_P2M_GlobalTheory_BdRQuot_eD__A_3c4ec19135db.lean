-- Prove2me | Theorems.hex_9a.hex_da.Thm_P2M_GlobalTheory_BdRQuot_eD__A_3c4ec19135db
-- name    : P2M_GlobalTheory_BdRQuot_eD__A_3c4ec19135db
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:34:17.370159+00:00
-- url     : https://prove2.me/theorems/9ada68eb-154f-560c-a359-150ef3d5ba01
-- title:
--   P2 M Global Theory Bd RQuot e D  A 3c4ec19135db: P2 M Global Theory Bd RQuot e D  A 3c4ec19135db
-- statement:
--   The P2 M Global Theory Bd RQuot e D  A 3c4ec19135db construction uses the P2 M Global Theory Bd RQuot e D  A 3c4ec19135db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamFilQuotientXiPowerAinf.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamFilQuotientXiPowerAinf.lean#L55-L59

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BdRQuot
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P}

theorem P2M_GlobalTheory_BdRQuot_eD__A_3c4ec19135db (T : LocTied l P AI) (a : Ainf l) :
    T.eD (P.ιB (AI.ιA a)) = Per.pD l (algebraMap (Per.Ainf l) (Per.AinfP l) a) := by sorry

alias «GlobalTheory».«BdRQuot».«eD_ιA» := P2M_GlobalTheory_BdRQuot_eD__A_3c4ec19135db

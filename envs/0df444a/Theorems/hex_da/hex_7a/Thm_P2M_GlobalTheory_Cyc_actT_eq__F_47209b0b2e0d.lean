-- Prove2me | Theorems.hex_da.hex_7a.Thm_P2M_GlobalTheory_Cyc_actT_eq__F_47209b0b2e0d
-- name    : P2M_GlobalTheory_Cyc_actT_eq__F_47209b0b2e0d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:46:19.167198+00:00
-- url     : https://prove2.me/theorems/da7aa9ed-0b82-599a-8d6f-07b8b004bfaa
-- title:
--   P2 M Global Theory Cyc act T eq  F 47209b0b2e0d: P2 M Global Theory Cyc act T eq  F 47209b0b2e0d
-- statement:
--   The P2 M Global Theory Cyc act T eq  F 47209b0b2e0d construction uses the P2 M Global Theory Cyc act T eq  F 47209b0b2e0d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFontaineThetaOnAinf.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFontaineThetaOnAinf.lean#L28-L36

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_8b.hex_29.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_InstIsAdicCompleteOCSpanSingletonSetCast
import Definitions.hex_a1.hex_09.Def_ReciprocityTheory_DualLattices_AinfFacts
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cyc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)

theorem P2M_GlobalTheory_Cyc_actT_eq__F_47209b0b2e0d (g : GQ l) (x : OCb l) : AI.actT g x = Formalism.Per.σF g x := by sorry

alias «GlobalTheory».«Cyc».«actT_eq_σF» := P2M_GlobalTheory_Cyc_actT_eq__F_47209b0b2e0d

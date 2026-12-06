-- Prove2me | Theorems.hex_85.hex_95.Thm_GlobalTheory_dcris_exact_strict_elementwise
-- name    : GlobalTheory.dcris_exact_strict_elementwise
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:46.576482+00:00
-- url     : https://prove2.me/theorems/85953441-174f-5dde-81b0-fdeb7bb92c9a
-- title:
--   Global Theory: dcris exact strict elementwise
-- statement:
--   The Global Theory construction uses the dcris exact strict elementwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DcrisExactStrictElementwiseCrystalline.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DcrisExactStrictElementwiseCrystalline.lean#L11-L22

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_10.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineDcrisStatement
import Definitions.hex_64.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DcrisExactStrictElementwiseCrystalline
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory

theorem GlobalTheory.dcris_exact_strict_elementwise : ∀ D : D7, Formalism.MainNotions.TruncatedSeriesCountingBounds.adm9 D := by sorry

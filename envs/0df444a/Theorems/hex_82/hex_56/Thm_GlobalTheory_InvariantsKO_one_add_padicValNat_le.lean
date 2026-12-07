-- Prove2me | Theorems.hex_82.hex_56.Thm_GlobalTheory_InvariantsKO_one_add_padicValNat_le
-- name    : GlobalTheory.InvariantsKO.one_add_padicValNat_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:03:25.799084+00:00
-- url     : https://prove2.me/theorems/8256f884-41c0-5e8d-8adf-c3245e878431
-- title:
--   Invariants KO: one add padic Val Nat le
-- statement:
--   The Invariants KO construction uses the one add padic Val Nat le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxLengthLocalInvariantsTwistedFractionModIntege.lean#L148-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxLengthLocalInvariantsTwistedFractionModIntege.lean#L148-L154

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_58.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CycZBridge
import Definitions.hex_d5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxLengthLocalInvariantsTwistedFractionModIntege
import Theorems.hex_2d.hex_cf.Thm_Formalism_BasicNotions_DGamMink_padicValNat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open GlobalTheory GlobalTheory.InvariantsKO

theorem GlobalTheory.InvariantsKO.one_add_padicValNat_le (l : ℕ) [Fact l.Prime] {n t : ℕ} (hn : 0 < n) (hnt : n < t) :
    1 + padicValNat l n ≤ 2 * t := by sorry

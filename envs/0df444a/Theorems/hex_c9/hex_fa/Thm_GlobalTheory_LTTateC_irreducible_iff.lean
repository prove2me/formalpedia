-- Prove2me | Theorems.hex_c9.hex_fa.Thm_GlobalTheory_LTTateC_irreducible_iff
-- name    : GlobalTheory.LTTateC.irreducible_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:51:05.219632+00:00
-- url     : https://prove2.me/theorems/c9fa0882-c756-58ca-829c-a76925e89670
-- title:
--   LTTate C: irreducible iff
-- statement:
--   The LTTate C construction uses the irreducible iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfHasSumZero.lean#L337-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemRangeOfHasSumZero.lean#L337-L367

import Mathlib
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_cf.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateAction
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Definitions.hex_f0.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsAdicCompleteOfLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfHasSumZero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LTTateC
open NumberField IsDedekindDomain ValuativeRel Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.BasicNotions.Examples₂.LB
open GlobalTheory.LocDict GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Prism GlobalTheory.LTTilt GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open Formalism.L2.Host
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime] {w : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.LTTateC.irreducible_iff (x : 𝒪[w.adicCompletion E]) :
    Irreducible x ↔ Valued.v (x : w.adicCompletion E) = WithZero.exp (-1 : ℤ) := by sorry

-- Prove2me | Theorems.hex_aa.hex_27.Thm_GlobalTheory_KA_TameLim_val_unit
-- name    : GlobalTheory.KA.TameLim.val_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T14:32:52.359093+00:00
-- url     : https://prove2.me/theorems/aa27f3de-d235-57b9-a61d-b05ae2e971c5
-- title:
--   Tame Lim: val unit
-- statement:
--   The Tame Lim construction uses the val unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameClassLimitOfNormCompatibleShapiroSystem.lean#L43-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameClassLimitOfNormCompatibleShapiroSystem.lean#L43-L56

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapPadicIntQbarContinuous
import Definitions.hex_2e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecCauchy
import Definitions.hex_50.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormIntCastLeOfDvd
import Definitions.hex_c0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameClassLimitOfNormCompatibleShapiroSystem
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_9b.hex_86.Thm_Formalism_L2_SG_Pf_NcVal_VolUT_val_unit
import Theorems.hex_85.hex_9e.Thm_Formalism_MainNotions_product_first_zeroth_parts_val_unit
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_e8.hex_d8.Thm_GlobalTheory_TorusCoord_val_unit
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
open GlobalTheory GlobalTheory.KA GlobalTheory.KA.TameLim
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.KA.TameLim.val_unit (r : ℕ) (x : (ZMod (l ^ r))ˣ) :
    (x : ZMod (l ^ r)).val = 0 ∨ ¬ l ∣ (x : ZMod (l ^ r)).val := by sorry

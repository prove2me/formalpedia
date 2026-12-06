-- Prove2me | Theorems.hex_97.hex_8f.Thm_GlobalTheory_WeakApproxGL_denseRange_inf
-- name    : GlobalTheory.WeakApproxGL.denseRange_inf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:12:39.261277+00:00
-- url     : https://prove2.me/theorems/978f34cb-dc5d-5c2c-a798-2e69a7902327
-- title:
--   Weak Approx GL: dense Range inf
-- statement:
--   The Weak Approx GL construction uses the dense Range inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsRatDetPos.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/ExistsRatDetPos.lean#L12-L17

import Mathlib
import Definitions.hex_65.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_GelfandKazhdanReal
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsEquivariantProjOfLeSumIrreducible
import Definitions.hex_47.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsRatDetPos
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.BorelCoh UpperTheory.V.TR
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.WeakApproxGL

theorem GlobalTheory.WeakApproxGL.denseRange_inf (F : Type) [Field F] [NumberField F] [IsTotallyReal F] :
    DenseRange ((pInf F).comp (algebraMap F (GlobalTheory.CuspRep.Ad F))) := by sorry

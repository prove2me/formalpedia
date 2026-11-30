-- Prove2me | Theorems.hex_57.hex_43.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3sub_Bs_le_694d4373c2d0
-- name    : P2M_Formalism_MainNotions_BridgeLemma__c3sub_Bs_le_694d4373c2d0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:58:31.394458+00:00
-- url     : https://prove2.me/theorems/57436e94-9d24-541e-bf7d-8f074ed69bab
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  c3sub Bs le 694d4373c2d0: P2 M Formalism Main Notions Bridge Lemma  c3sub Bs le 694d4373c2d0
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  c3sub Bs le 694d4373c2d0 construction uses the P2 M Formalism Main Notions Bridge Lemma  c3sub Bs le 694d4373c2d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L120-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L120-L138

import Definitions.hex_ef.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_PrimitiveMeanOverWords
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_3c.hex_e5.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_IdxRules
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_MainNotions_BridgeLemma__c3sub_Bs_le_694d4373c2d0 (M : LatticeW D)
    (hM : Module.Finite (𝓞 D.host.E) M ∧ Module.Projective (𝓞 D.host.E) M ∧ finrank (𝓞 D.host.E) M ≤ D.R.k)
    (j : ℕ) (hj : 1 ≤ j) : (((sublatticesAtLevel D M j).encard : ℕ∞) : ℝ≥0∞) ≤ levelWeight D j := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«c3sub_Bs_le» := P2M_Formalism_MainNotions_BridgeLemma__c3sub_Bs_le_694d4373c2d0

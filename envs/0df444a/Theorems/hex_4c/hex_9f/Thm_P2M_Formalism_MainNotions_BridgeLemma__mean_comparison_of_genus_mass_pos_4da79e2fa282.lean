-- Prove2me | Theorems.hex_4c.hex_9f.Thm_P2M_Formalism_MainNotions_BridgeLemma__mean_comparison_of_genus_mass_pos_4da79e2fa282
-- name    : P2M_Formalism_MainNotions_BridgeLemma__mean_comparison_of_genus_mass_pos_4da79e2fa282
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:23:59.426131+00:00
-- url     : https://prove2.me/theorems/4c9fba28-aac9-4aa0-9ca3-2b0b7b8f6017
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  mean comparison of genus mass pos 4da79e2fa282: P2 M Formalism Main Notions Bridge Lemma  mean comparison of genus mass pos 4da79e2fa282
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  mean comparison of genus mass pos 4da79e2fa282 construction uses the P2 M Formalism Main Notions Bridge Lemma  mean comparison of genus mass pos 4da79e2fa282 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L637-L675
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L637-L675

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
variable (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word)

theorem P2M_Formalism_MainNotions_BridgeLemma__mean_comparison_of_genus_mass_pos_4da79e2fa282 {C' Cl Cg cb Cu cT CT C0 A A1 : ℝ}
    (hC1 : UnitaryVolumeMass.congruence_at_split_frobenius_holds D large₂ u u' C' Cl Cg cb Cu cT CT C0 A A1) (hM : MeanOverWordsEqGenus D u)
    (hpos : GenusMassPositive D large₂ u u' C' Cl Cg cb Cu cT CT C0 A) :
    PrimitiveMeanOverWords D large₂ u u' C' Cl Cg cb Cu cT CT C0 A A1 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«mean_comparison_of_genus_mass_pos» := P2M_Formalism_MainNotions_BridgeLemma__mean_comparison_of_genus_mass_pos_4da79e2fa282

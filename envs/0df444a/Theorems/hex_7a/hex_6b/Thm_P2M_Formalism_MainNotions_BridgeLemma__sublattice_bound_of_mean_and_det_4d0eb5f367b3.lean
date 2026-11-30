-- Prove2me | Theorems.hex_7a.hex_6b.Thm_P2M_Formalism_MainNotions_BridgeLemma__sublattice_bound_of_mean_and_det_4d0eb5f367b3
-- name    : P2M_Formalism_MainNotions_BridgeLemma__sublattice_bound_of_mean_and_det_4d0eb5f367b3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:19:03.86571+00:00
-- url     : https://prove2.me/theorems/7a6bd479-1bdb-5217-ba6c-47a5b08fdc13
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  sublattice bound of mean and det 4d0eb5f367b3: P2 M Formalism Main Notions Bridge Lemma  sublattice bound of mean and det 4d0eb5f367b3
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  sublattice bound of mean and det 4d0eb5f367b3 construction uses the P2 M Formalism Main Notions Bridge Lemma  sublattice bound of mean and det 4d0eb5f367b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L353-L501
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GenusMassPosOfMassLowerBound.lean#L353-L501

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

theorem P2M_Formalism_MainNotions_BridgeLemma__sublattice_bound_of_mean_and_det_4d0eb5f367b3 {C' Cl Cg cb Cu cT CT C0 A A1 : ℝ} (hA : 0 ≤ A1)
    (h1 : PrimitiveMeanOverWords D large₂ u u' C' Cl Cg cb Cu cT CT C0 A A1) (hdet : GramDeterminantIsNatural D u) (hproj : SublatticeFGProjectiveRankLe D u) :
    QuadrupleMeanBound D large₂ u u' C' Cl Cg cb Cu cT CT C0 A A1 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«sublattice_bound_of_mean_and_det» := P2M_Formalism_MainNotions_BridgeLemma__sublattice_bound_of_mean_and_det_4d0eb5f367b3

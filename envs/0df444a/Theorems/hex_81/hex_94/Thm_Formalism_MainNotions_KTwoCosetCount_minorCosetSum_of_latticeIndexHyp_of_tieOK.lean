-- Prove2me | Theorems.hex_81.hex_94.Thm_Formalism_MainNotions_KTwoCosetCount_minorCosetSum_of_latticeIndexHyp_of_tieOK
-- name    : Formalism.MainNotions.KTwoCosetCount.minorCosetSum_of_latticeIndexHyp_of_tieOK
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:02:54.497139+00:00
-- url     : https://prove2.me/theorems/8194ebb0-6912-56ea-badb-e69faab4a038
-- title:
--   KTwo Coset Count: minor Coset Sum of lattice Index Hyp of tie OK
-- statement:
--   The KTwo Coset Count construction uses the minor Coset Sum of lattice Index Hyp of tie OK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorCosetSumOfLatticeIndexHypOfTieOK.lean#L130-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorCosetSumOfLatticeIndexHypOfTieOK.lean#L130-L168

import Definitions.hex_72.hex_32.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoCosetCount
import Definitions.hex_18.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorCosetSumOfLatticeIndexHypOfTieOK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KTwoCosetCount
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.MainNotions.KTwoCosetCount.minorCosetSum_of_latticeIndexHyp_of_tieOK (hNT : KTwoMinorIntegrality.NormLB) (hLS : KTwoMinorIntegrality.LatSum) (hMI : KTwoMinorIntegrality.MinorInt) (large₂ : SizeData₂ D)
    (X : TermTie D) {C' Cl Cg cb Cu cT CT C0 : ℝ} (hH : LatticeIndexAndWeightTheory.Hyp D large₂ C' Cl Cg cb Cu cT CT C0) (CH : ℝ) {u : D.what₂.Word}
    (hT : LatticeIndexAndWeightTheory.TieOK X u) : KappaEndpoints.MinorCosetSum large₂ X u CH (ccOf CH Cl) := by sorry

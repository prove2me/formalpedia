-- Prove2me | Theorems.hex_b0.hex_97.Thm_GlobalTheory_CMTransference_majSq_intCast_smul
-- name    : GlobalTheory.CMTransference.majSq_intCast_smul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:26:34.231476+00:00
-- url     : https://prove2.me/theorems/b097af72-30f3-4357-9591-fa00a44c0bb4
-- title:
--   CMTransference: maj Sq int Cast smul
-- statement:
--   The CMTransference construction uses the maj Sq int Cast smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmApproximationTransference.lean#L264-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmApproximationTransference.lean#L264-L267

import Mathlib
import Definitions.hex_ba.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CoveringRadiusStatement
import Definitions.hex_77.hex_87.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_Transference
import Definitions.hex_81.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BabaiCovering
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ConjugateConjugate
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMTransference
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
variable {K : Type} [Field K] [NumberField K] {r : ℕ} {ι : Type} [Fintype ι]
variable (p : ℕ) (σ : ι → K →+* ℂ) (Q : ι → Matrix (Fin r) (Fin r) ℂ)

theorem GlobalTheory.CMTransference.majSq_intCast_smul (d : ℤ) (x : Fin r → K) :
    majSq σ Q ((d : K) • x) = (d : ℝ) ^ 2 * majSq σ Q x := by sorry

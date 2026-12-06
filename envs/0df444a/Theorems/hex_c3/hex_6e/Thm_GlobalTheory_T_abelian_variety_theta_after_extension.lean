-- Prove2me | Theorems.hex_c3.hex_6e.Thm_GlobalTheory_T_abelian_variety_theta_after_extension
-- name    : GlobalTheory.T.abelian_variety_theta_after_extension
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:24:25.969492+00:00
-- url     : https://prove2.me/theorems/c36e3f84-5e5b-52da-a88e-4a50988ef07b
-- title:
--   T: abelian variety theta after extension
-- statement:
--   The T construction uses the abelian variety theta after extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyThetaAfterExtensionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyThetaAfterExtensionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyThetaAfterExtension
import Mathlib
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCompOfIsGrpPullback
import Definitions.hex_da.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyThetaAfterExtensionStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.abelian_variety_theta_after_extension : ∀ (K : Type) [Field K] (P : PPAS (Sp K)), ∃ (F : Type) (_ : Field F) (_ : Algebra K F), FiniteDimensional K F ∧ ∃ (Q : PPAS (Sp F)) (ψ : Q.A.left ⟶ P.A.left), Q.IsPull P (Spec.map (CommRingCat.ofHom (algebraMap K F))) ψ ∧ Q.HasTheta := by sorry

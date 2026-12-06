-- Prove2me | Theorems.hex_5d.hex_f6.Thm_GlobalTheory_ThetaFinite_exists_finite_hasTheta
-- name    : GlobalTheory.ThetaFinite.exists_finite_hasTheta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:21:57.104349+00:00
-- url     : https://prove2.me/theorems/5df6a07b-26d6-5f6f-b428-4a20d5e1b0c0
-- title:
--   Theta Finite: exists finite has Theta
-- statement:
--   The Theta Finite construction uses the exists finite has Theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyThetaAfterExtension.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianVarietyThetaAfterExtension.lean#L14-L18

import Mathlib
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCompOfIsGrpPullback
import Definitions.hex_34.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgClosedPrincipallyPolarizedHasThetaStatement
import Definitions.hex_68.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDescentFiniteExtension
import Definitions.hex_d6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyThetaAfterExtension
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open GlobalTheory GlobalTheory.ThetaFinite

theorem GlobalTheory.ThetaFinite.exists_finite_hasTheta : ∀ (K : Type) [Field K] (P : PPAS (Sp K)), ∃ (F : Type) (_ : Field F) (_ : Algebra K F), FiniteDimensional K F ∧ ∃ (Q : PPAS (Sp F)) (ψ : Q.A.left ⟶ P.A.left), Q.IsPull P (Spec.map (CommRingCat.ofHom (algebraMap K F))) ψ ∧ Q.HasTheta := by sorry

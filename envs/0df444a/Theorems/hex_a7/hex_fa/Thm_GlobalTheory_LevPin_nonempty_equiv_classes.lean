-- Prove2me | Theorems.hex_a7.hex_fa.Thm_GlobalTheory_LevPin_nonempty_equiv_classes
-- name    : GlobalTheory.LevPin.nonempty_equiv_classes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:35:50.599072+00:00
-- url     : https://prove2.me/theorems/a7fa9dcf-e370-580f-afc3-512497d66d52
-- title:
--   Lev Pin: nonempty equiv classes
-- statement:
--   The Lev Pin construction uses the nonempty equiv classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyEquivClassSet.lean#L154-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyEquivClassSet.lean#L154-L180

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Definitions.hex_fa.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VarietyWithModels
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivComp
import Definitions.hex_90.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniformisationDictionaryCharacterLaws
import Definitions.hex_88.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComponentLatticeMarkingAdelic
import Definitions.hex_c0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingComponentUniqueFrameUniqueArithmeticGroup
import Definitions.hex_03.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DictIsUnifOfMarkingRuleDictionary
import Definitions.hex_43.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingRuleTranslateStable
import Definitions.hex_77.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemLevelKOfSameMarkAndFrame
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemberDictionaryFramesOrthonormalUnit
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_c1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyEquivClassSet
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_58.hex_24.Thm_GlobalTheory_ShFam_Amb_cm
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.ShFam Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Member
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.LevPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.Mass Formalism.IndefR.Lev Formalism.L2.DIV
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {σ : c.F →+* ℂ} {V : HSp D} {r : ℕ}

theorem GlobalTheory.LevPin.nonempty_equiv_classes (C : Ctx Xo c σ V r) (hC : C.OK) (dict : GA D V → Σ k, Frame (C.M.X k).Ψ r)
    (hd : C.IsDict dict) {Kf : Subgroup (GA D V)} (hK : IsLevelK V l.M Kf)
    (K : Subgroup (UA D.sp.cm V.gram))
    (hKK : ∀ x ∈ Kf, finP V x ∈ K) (hKK' : ∀ x ∈ K, ∃ y ∈ Kf, finP V y = x) :
    Nonempty (Fin C.F.n ≃ Formalism.UG.ClassSet (UQ D.sp.cm V.gram) K) := by sorry

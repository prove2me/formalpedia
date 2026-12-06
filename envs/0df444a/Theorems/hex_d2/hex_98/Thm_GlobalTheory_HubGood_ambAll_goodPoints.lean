-- Prove2me | Theorems.hex_d2.hex_98.Thm_GlobalTheory_HubGood_ambAll_goodPoints
-- name    : GlobalTheory.HubGood.ambAll_goodPoints
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:44:20.473889+00:00
-- url     : https://prove2.me/theorems/d298ad8a-1afb-5884-b5cc-e2da5bcfc93c
-- title:
--   Hub Good: amb All good Points
-- statement:
--   The Hub Good construction uses the amb All good Points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AmbientConditionsAtGood.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AmbientConditionsAtGood.lean#L16-L26

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_ff.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientFiltrationEveryDeclarationStatement
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientDualCrystallineAndPureOfDecompStatement
import Definitions.hex_71.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmG2OfDecompositionStatement
import Definitions.hex_fb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientJumpBlockOfAdmissibleDecompositionStatement
import Definitions.hex_7e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientConditionsAtGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.HubGood

theorem GlobalTheory.HubGood.ambAll_goodPoints : GlobalTheory.Published.FontaineBcris → ∀ (D : D7) (L : SizeData₂ D) (X : KillingConditions.HubData D), AdmissibleParameterJ.DeRhamFamilyAway D → AdmissibleParameterJ.ConclusionJa D → AdmissibleParameterJ.jcCondition L → GlobalTheory.PtCore.PtFam D X.r X.ρ → ∀ i : D.nd.Loc, D.nd.l i ∉ TwistedPlaces.gset D → ∀ π ∈ D.nd.Zgood i, EmbeddingTypes.ambT2 (D := D) i (X.ρ i) π (X.dc i) ∧ EmbeddingTypes.ambW (D := D) i (X.ρ i) π (X.dc i) ∧ EmbeddingTypes.ambFil (D := D) i (X.r i) (X.ρ i) π (X.dc i) ∧ EmbeddingTypes.ambBlock (D := D) i (X.r i) (X.ρ i) π := by sorry

-- Prove2me | Theorems.hex_8b.hex_79.Thm_GlobalTheory_WeightExponents_wtA_apply
-- name    : GlobalTheory.WeightExponents.wtA_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:54:16.737916+00:00
-- url     : https://prove2.me/theorems/8b79364b-e2b3-508b-ad63-465d9c93e1a6
-- title:
--   Weight Exponents: wt A apply
-- statement:
--   The Weight Exponents construction uses the wt A apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WeightExponentsEmbeddingsDegree.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WeightExponentsEmbeddingsDegree.lean#L33-L39

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_37.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightExponentsEmbeddingsDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF (AvFSt HTFSt UpFSt)
open GlobalTheory.RunDepth GlobalTheory.CharDepth
noncomputable section
open GlobalTheory GlobalTheory.WeightExponents
open Classical

theorem GlobalTheory.WeightExponents.wtA_apply {D : D7} {j : ℕ} (w : WeightFamilies.Wt D j) (τ : D.host.E →+* ℂ) (i : ℕ) :
    wtA w (τ, i) = ∑ t : D.what₂.Tau, ((if τ = DV.tauEmb D t then ext0 (w.aP t) i else 0) +
      if τ = ComplexEmbedding.conjugate (DV.tauEmb D t) then ext0 (w.aM t) i else 0) := by sorry

-- Prove2me | Theorems.hex_a7.hex_b5.Thm_GlobalTheory_ShFam_Pad_BCEx_exists_map
-- name    : GlobalTheory.ShFam.Pad.BCEx.exists_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:26:18.843489+00:00
-- url     : https://prove2.me/theorems/a7b5b6a5-1e62-56f6-ad9e-4db1d888b6f4
-- title:
--   BCEx: exists map
-- statement:
--   The BCEx construction uses the exists map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsLocalization.lean#L123-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsLocalization.lean#L123-L179

import Mathlib
import Definitions.hex_5c.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ScaledTwistingSheafSpec
import Definitions.hex_da.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPullbackOfNormalFlatProj
import Definitions.hex_07.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemBasesNonempty
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_66.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoStalkMapOfFlatOfSurjectiveOnStalks
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ExistsGoodLevel
import Definitions.hex_9c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocalization
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_2e.Thm_GlobalTheory_AmpleCrit_exists_map
import Theorems.hex_e9.hex_50.Thm_GlobalTheory_ArcSeries_exists_map
import Theorems.hex_ea.hex_db.Thm_GlobalTheory_ConjPermutes_exists_map
import Theorems.hex_08.hex_f0.Thm_GlobalTheory_Ex_TorsMatch_exists_map
import Theorems.hex_2e.hex_49.Thm_GlobalTheory_TripleGlue_DensePart_exists_map
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.BCEx
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {p : ℕ} {W : ValuationSubring ℂ}
variable {l : Level H} {c : Coeff l}
variable {Xo : Moduli Dw l}

theorem GlobalTheory.ShFam.Pad.BCEx.exists_map (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F))
    (Y' : Model Xo c (c.V W).subtype) (b : 𝓞 c.F →+* c.V W) (hb : ∀ x, ((b x : c.V W) : c.F) = (x : c.F))
    (h : Dominates Y Y' b) : ∃ (f : pullback Y.s (spMap b) ⟶ Y'.X) (a : Xo.XF c ⟶ pullback Y.s (spMap b)),
      f ≫ Y'.s = pullback.snd _ _ ∧ a ≫ pullback.fst _ _ = Y.j ∧ IsPullback a (𝟙 _) f Y'.j ∧ Dense (Set.range a) := by sorry

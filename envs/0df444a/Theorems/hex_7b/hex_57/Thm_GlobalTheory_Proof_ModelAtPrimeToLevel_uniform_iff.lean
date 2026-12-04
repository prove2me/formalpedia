-- Prove2me | Theorems.hex_7b.hex_57.Thm_GlobalTheory_Proof_ModelAtPrimeToLevel_uniform_iff
-- name    : GlobalTheory.Proof.ModelAtPrimeToLevel.uniform_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:20:19.781321+00:00
-- url     : https://prove2.me/theorems/7b572121-1b0f-591f-8665-0f16a743d842
-- title:
--   Model At Prime To Level: uniform iff
-- statement:
--   The Model At Prime To Level construction uses the uniform iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ModelAtBare.lean#L54-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ModelAtBare.lean#L54-L73

import Mathlib
import Definitions.hex_92.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_UnifAt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_UniformizationClosedSplit
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ModelAtBare
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ModelAtPrimeToLevel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.UniformizationClosedSplit
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}

theorem GlobalTheory.Proof.ModelAtPrimeToLevel.uniform_iff (Xo : Moduli Dw l) (c : Coeff l) (la : HeightOneSpectrum (𝓞 c.F))
    (P : ∀ (O : Type) (_ : CommRing O) (β : O →+* c.F), Model Xo c β → Prop) :
    (∃ (O : Type) (i : CommRing O) (β : O →+* c.F) (Y : Model Xo c β), P O i β Y ∧
      ∀ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la T.V io e →
        ∃ b : O →+* T.V, (algebraMap T.V T.Fr).comp b = io.comp β) ↔
    ∀ (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la T.V io e →
      ∃ (O : Type) (i : CommRing O) (β : O →+* c.F) (b : O →+* T.V) (Y : Model Xo c β),
        (∀ x : O, algebraMap T.V T.Fr (b x) = io (β x)) ∧ P O i β Y := by sorry

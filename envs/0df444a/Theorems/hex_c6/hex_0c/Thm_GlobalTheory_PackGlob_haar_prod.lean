-- Prove2me | Theorems.hex_c6.hex_0c.Thm_GlobalTheory_PackGlob_haar_prod
-- name    : GlobalTheory.PackGlob.haar_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:38:45.385468+00:00
-- url     : https://prove2.me/theorems/c60c1675-c1f4-563c-b260-6e230a9f0112
-- title:
--   Pack Glob: haar prod
-- statement:
--   The Pack Glob construction uses the haar prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealVectorsAllPlacesOfLocalData.lean#L23-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealVectorsAllPlacesOfLocalData.lean#L23-L60

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_16.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Adapted
import Definitions.hex_0d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEmbeddingStabilizer
import Definitions.hex_20.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralRealUnitaryHaarEqProdUpqHaar
import Definitions.hex_02.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealVectorsAllPlacesOfLocalData
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PackGlob
open GlobalTheory.PackLoc
variable {D : D7}

theorem GlobalTheory.PackGlob.haar_prod {Y : HSp D} {S' : D.what₂.Tau → SPar} (M₀ : DSModel Y S') {θ : InfFam D} (hθ : IsInfFam θ)
    (m : Measure (GinfC Y)) (hm : m.IsHaarMeasure) : ∃ κ : ℝ, 0 < κ ∧ ∀ (𝕜 : Type) [RCLike 𝕜]
      (F : D.what₂.Tau → Matrix (Fin Y.rank) (Fin Y.rank) ℂ → 𝕜),
      ((∀ τ, Integrable (fun u => F τ (ptY M₀ τ u)) (Formalism.REAL.muG (M₀.ε τ))) →
        Integrable (fun h : GinfC Y => ∏ τ, F τ (GlobalTheory.SepPer.cmp θ τ (h : GA D Y))) m) ∧
      ∫ h : GinfC Y, ∏ τ, F τ (GlobalTheory.SepPer.cmp θ τ (h : GA D Y)) ∂m =
        κ • ∏ τ, ∫ u, F τ (ptY M₀ τ u) ∂(Formalism.REAL.muG (M₀.ε τ)) := by sorry

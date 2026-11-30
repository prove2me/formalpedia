-- Prove2me | Theorems.hex_54.hex_8f.Thm_GlobalTheory_Ker_MovLev_agree_of_mov
-- name    : GlobalTheory.Ker.MovLev.agree_of_mov
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:35:45.224456+00:00
-- url     : https://prove2.me/theorems/548fcec3-8951-543a-8743-d519b1e7e632
-- title:
--   Mov Lev: agree of mov
-- statement:
--   The Mov Lev construction uses the agree of mov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticesAtLevel.lean#L271-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SelfDualLatticesAtLevel.lean#L271-L290

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCommonSmulMem
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.MovLev
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Member (cF)
open GlobalTheory.AdLat (hermA sg latOf)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {k : ℕ}

theorem GlobalTheory.Ker.MovLev.agree_of_mov (P : Submonoid (𝓞 D.host.F)) (I : Ideal (𝓞 D.host.F))
    (hP : ∀ v : HeightOneSpectrum (𝓞 D.host.F), ¬ I ≤ v.asIdeal → ∃ s ∈ P, s ∈ v.asIdeal)
    {g : GL (Fin k) (AfE D)} {Λ L : Lt D.host.E k} (hΛ : Λ.FG)
    (hs : Submodule.span D.host.E (Λ : Set (Fin k → D.host.E)) = ⊤) (hL : L.FG) (h : IsMov g.1 Λ L)
    (ht : ∀ u, lf (idem I) • (g.1 *ᵥ u) = lf (idem I) • u) :
    ∃ s ∈ P, (∀ v ∈ L, algebraMap (𝓞 D.host.F) (𝓞 D.host.E) s • v ∈ Λ) ∧
      ∀ v ∈ Λ, algebraMap (𝓞 D.host.F) (𝓞 D.host.E) s • v ∈ L := by sorry

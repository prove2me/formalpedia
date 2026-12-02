-- Prove2me | Theorems.hex_85.hex_ce.Thm_GlobalTheory_Ker_ZakEx_exists_extension
-- name    : GlobalTheory.Ker.ZakEx.exists_extension
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T11:59:39.064621+00:00
-- url     : https://prove2.me/theorems/85ce7451-6037-505e-8107-9f01fcb0b2c7
-- title:
--   Zak Ex: exists extension
-- statement:
--   The Zak Ex construction uses the exists extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AdelicZakThetaExistsUnique.lean#L38-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AdelicZakThetaExistsUnique.lean#L38-L104

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_99.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussRMulFactor
import Definitions.hex_7a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisGFixOfMemLattice
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticCharacterRealFinitePointsMatchStatement
import Definitions.hex_de.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpaceStatement
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompactStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.ZakEx
open GlobalTheory.WeilVacMove
variable {D : D7} {S T : HSp D}

theorem GlobalTheory.Ker.ZakEx.exists_extension {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (p : WO S T →+ V) (hp : Continuous p) (F : V → ℂ) (hF : ContDiff ℝ ∞ F)
    (O : AddSubgroup (WO S T)) (hO : IsOpen (O : Set (WO S T))) (hre : ∀ w, IsRealPt w → w ∈ O)
    (hcov : ∀ w, ∃ γ ∈ ratL T S, w - γ ∈ O)
    (hq : ∀ δ ∈ ratL T S, δ ∈ O → ∀ w ∈ O, F (p (w + δ)) = ψ (-symplOH S T δ w) * F (p w))
    (hl : ∀ u ∈ O, IsFinPt u → p u = 0 ∧ ∀ w ∈ O, ψ (symplOH S T w u) = 1) :
    ∃ f, IsThetaFunO ψ S T f ∧ ∀ w, IsRealPt w → f w = F (p w) := by sorry

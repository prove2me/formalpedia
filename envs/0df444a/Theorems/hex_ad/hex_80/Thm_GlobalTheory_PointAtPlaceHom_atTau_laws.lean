-- Prove2me | Theorems.hex_ad.hex_80.Thm_GlobalTheory_PointAtPlaceHom_atTau_laws
-- name    : GlobalTheory.PointAtPlaceHom.atTau_laws
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:53:25.279122+00:00
-- url     : https://prove2.me/theorems/ad800eb9-d2f0-5e8a-8a3c-233b14d51072
-- title:
--   Point At Place Hom: at Tau laws
-- statement:
--   The Point At Place Hom construction uses the at Tau laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousOnAtTau.lean#L138-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousOnAtTau.lean#L138-L141

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PointAtPlaceHom
open GlobalTheory.PointAtPlace
variable {D : D7} {θ : InfF D}

theorem GlobalTheory.PointAtPlaceHom.atTau_laws : ∀ (D : D7) (θ : InfF D), IsInfFam θ → ∀ (V : HSp D) (τ : D.what₂.Tau), (∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∃! h, IsAtTau θ V τ g h) ∧ atTau θ V τ 1 = 1 ∧ (∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ g' ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), atTau θ V τ (g * g') = atTau θ V τ g * atTau θ V τ g') ∧ (∀ g, ∀ k ∈ GfC V, atTau θ V τ g * k = k * atTau θ V τ g) ∧ ContinuousOn (atTau θ V τ) (Formalism.QuantumDeterminants.UH (gramAt D V τ)) := by sorry

-- Prove2me | Theorems.hex_aa.hex_bf.Thm_GlobalTheory_MixModel_HypDec_integrandT_eq
-- name    : GlobalTheory.MixModel.HypDec.integrandT_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:25:49.020135+00:00
-- url     : https://prove2.me/theorems/aabf6c1c-2fb7-5df9-8962-9b5256b56f24
-- title:
--   Hyp Dec: integrand T eq
-- statement:
--   The Hyp Dec construction uses the integrand T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/WittDecompSymplInclIsotropicInclAnisotropic.lean#L291-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/WittDecompSymplInclIsotropicInclAnisotropic.lean#L291-L296

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_f6.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ContinuousResTSymm
import Definitions.hex_4d.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompProjAnisotropicAnisotropicEmbedding
import Definitions.hex_b7.hex_83.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittHyperbolicAnisotropicCommuteLevi
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixModel
variable {D : D7}
open GlobalTheory.MixModel.HypDec
variable {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D)
variable {S} {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.MixModel.HypDec.integrandT_eq (f : WO S T → ℂ) (y : Mx D S.rank ρ) (ξ : Mx D ρ S.rank) (w₀ : WO S T₀) :
    heisO ψ S T (d.incX S ξ) (heisO ψ S T (d.incAdj S y) (heisO ψ S T (d.inc0 S w₀) f)) 0 =
      ψ (symplOH S T (d.incX S ξ) (d.incAdj S y)) * f (d.incX S ξ + d.incAdj S y + d.inc0 S w₀) := by sorry

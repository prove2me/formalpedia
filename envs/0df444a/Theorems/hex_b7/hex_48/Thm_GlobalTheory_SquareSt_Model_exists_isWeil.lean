-- Prove2me | Theorems.hex_b7.hex_48.Thm_GlobalTheory_SquareSt_Model_exists_isWeil
-- name    : GlobalTheory.SquareSt.Model.exists_isWeil
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:56:19.648957+00:00
-- url     : https://prove2.me/theorems/b748f2ec-502d-5ac1-8c8f-1e0ff5f94206
-- title:
--   Model: exists is Weil
-- statement:
--   The Model construction uses the exists is Weil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HeckeThetaIntegrals/ExistsNeZeroOfIsMatch.lean#L110-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/HeckeThetaIntegrals/ExistsNeZeroOfIsMatch.lean#L110-L122

import Mathlib
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_ec.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterInfinityExponentGroupLaws
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_e9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MemMulAAOfTrace
import Definitions.hex_8b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnThetaDefinite
import Definitions.hex_dc.hex_91.Def_Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_ExistsHaarFundDom
import Definitions.hex_3a.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LowVanishFockOfLowVanish
import Definitions.hex_1a.hex_49.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ExistsNeZeroOfIsMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open GlobalTheory GlobalTheory.SquareSt GlobalTheory.SquareSt.Model
variable {D : D7}

theorem GlobalTheory.SquareSt.Model.exists_isWeil (hW : GlobalTheory.Published.WeilRepresentationUnitaryPair) {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1))
    (ε : Bool) (M X : HSp D) {χ χ' : (AE D)ˣ →* Circle} (h1 : IsHeckeChar D χ) (h2 : IsHeckeChar D χ') (r1 : ResEta D χ M.rank)
    (r2 : ResEta D χ' X.rank) : ∃ ω, IsWeil ψ ε M X χ χ' ω := by sorry

-- Prove2me | Theorems.hex_90.hex_f5.Thm_P2M_GlobalTheory_CompanionTheory_NormGauss_continuous_trace__8e2b4c37148a
-- name    : P2M_GlobalTheory_CompanionTheory_NormGauss_continuous_trace__8e2b4c37148a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:26:28.08404+00:00
-- url     : https://prove2.me/theorems/90f5e0a5-9fac-5be9-8cf8-fa085d4c3f69
-- title:
--   P2 M Global Theory Companion Theory Norm Gauss continuous trace  8e2b4c37148a: P2 M Global Theory Companion Theory Norm Gauss continuous trace  8e2b4c37148a
-- statement:
--   The P2 M Global Theory Companion Theory Norm Gauss continuous trace  8e2b4c37148a construction uses the P2 M Global Theory Companion Theory Norm Gauss continuous trace  8e2b4c37148a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulIntInd.lean#L154-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulIntInd.lean#L154-L160

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormGauss
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [hE : Fact (Module.finrank F E = 2)]

theorem P2M_GlobalTheory_CompanionTheory_NormGauss_continuous_trace__8e2b4c37148a (h1 : ord (algebraMap F E (unifUnit F : F)) = 1) :
    Continuous (Algebra.trace F E) := by sorry

alias «GlobalTheory».«CompanionTheory».«NormGauss».«continuous_trace'» := P2M_GlobalTheory_CompanionTheory_NormGauss_continuous_trace__8e2b4c37148a

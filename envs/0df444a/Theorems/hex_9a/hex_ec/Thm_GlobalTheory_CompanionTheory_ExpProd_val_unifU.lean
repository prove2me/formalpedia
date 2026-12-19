-- Prove2me | Theorems.hex_9a.hex_ec.Thm_GlobalTheory_CompanionTheory_ExpProd_val_unifU
-- name    : GlobalTheory.CompanionTheory.ExpProd.val_unifU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:13:23.479057+00:00
-- url     : https://prove2.me/theorems/9aecd9a6-078b-54cb-9c28-d489bfe27186
-- title:
--   Exp Prod: val unif U
-- statement:
--   The Exp Prod construction uses the val unif U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExponentToSaturation.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExponentToSaturation.lean#L22-L36

import Mathlib
import Definitions.hex_63.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ExpToSat
import Definitions.hex_45.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_SatakeSocle_SatBridge
import Definitions.hex_fe.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardBlocksExponent
import Definitions.hex_10.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpSat
import Definitions.hex_56.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SatBridge
import Definitions.hex_53.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPowTendstoZero
import Definitions.hex_d4.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetQuotientEigenvector
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_78.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentToSaturation
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.CuspRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExpProd

theorem GlobalTheory.CompanionTheory.ExpProd.val_unifU (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    valuation k ((Zls.unifU k : kˣ) : k) = uniformizer k := by sorry

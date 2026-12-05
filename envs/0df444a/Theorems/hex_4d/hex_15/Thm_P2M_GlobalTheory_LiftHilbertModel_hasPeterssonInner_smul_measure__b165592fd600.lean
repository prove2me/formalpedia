-- Prove2me | Theorems.hex_4d.hex_15.Thm_P2M_GlobalTheory_LiftHilbertModel_hasPeterssonInner_smul_measure__b165592fd600
-- name    : P2M_GlobalTheory_LiftHilbertModel_hasPeterssonInner_smul_measure__b165592fd600
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:49:06.27738+00:00
-- url     : https://prove2.me/theorems/4d157dbd-9a14-5f44-aae4-1b8fd42b89c0
-- title:
--   P2 M Global Theory Lift Hilbert Model has Petersson Inner smul measure  b165592fd600: P2 M Global Theory Lift Hilbert Model has Petersson Inner smul measure  b165592fd600
-- statement:
--   The P2 M Global Theory Lift Hilbert Model has Petersson Inner smul measure  b165592fd600 construction uses the P2 M Global Theory Lift Hilbert Model has Petersson Inner smul measure  b165592fd600 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftHilbertModelInjectiveContainsGoodForms.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftHilbertModelInjectiveContainsGoodForms.lean#L18-L27

import Mathlib
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Definitions.hex_f5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftHilbertModelInjectiveContainsGoodForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
open GlobalTheory GlobalTheory.LiftHilbertModel
open Formalism.IndefR.Mult GlobalTheory.HilbertLevels

theorem P2M_GlobalTheory_LiftHilbertModel_hasPeterssonInner_smul_measure__b165592fd600 {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (μ : Measure (GA D V))
    (𝓕 : Set (GA D V)) {T T' : MMap M} {c : ℂ} {a : ℝ} (ha : 0 ≤ a) (h : IsMultIP M μ 𝓕 T T' c) :
    IsMultIP M (ENNReal.ofReal a • μ) 𝓕 T T' ((a : ℂ) * c) := by sorry

alias «GlobalTheory».«LiftHilbertModel».«hasPeterssonInner_smul_measure'» := P2M_GlobalTheory_LiftHilbertModel_hasPeterssonInner_smul_measure__b165592fd600

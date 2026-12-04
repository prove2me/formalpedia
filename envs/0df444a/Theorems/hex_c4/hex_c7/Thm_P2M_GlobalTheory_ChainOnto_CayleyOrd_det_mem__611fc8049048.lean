-- Prove2me | Theorems.hex_c4.hex_c7.Thm_P2M_GlobalTheory_ChainOnto_CayleyOrd_det_mem__611fc8049048
-- name    : P2M_GlobalTheory_ChainOnto_CayleyOrd_det_mem__611fc8049048
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:12:19.568025+00:00
-- url     : https://prove2.me/theorems/c4c7f441-9927-5303-8a96-3b32b9cdd62a
-- title:
--   P2 M Global Theory Chain Onto Cayley Ord det mem  611fc8049048: P2 M Global Theory Chain Onto Cayley Ord det mem  611fc8049048
-- statement:
--   The P2 M Global Theory Chain Onto Cayley Ord det mem  611fc8049048 construction uses the P2 M Global Theory Chain Onto Cayley Ord det mem  611fc8049048 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OrderDetOneAddOfIntegralInverseUnitary.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/OrderDetOneAddOfIntegralInverseUnitary.lean#L29-L33

import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrderDetOneAddOfIntegralInverseUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep
open GlobalTheory.FinZeta (Gv embV Kv VacFin IsLocKer KerU)
open GlobalTheory.SphTheta (IsStd CayleyRule intMat liftPar)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke IsCommensurated Tj SatU ordL Ov)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.CayleyOrd
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem P2M_GlobalTheory_ChainOnto_CayleyOrd_det_mem__611fc8049048 {n : ℕ} {x : Matrix (Fin n) (Fin n) L} (hx : x ∈ intMat L (Fin n) (Fin n)) :
    x.det ∈ Formalism.UG.intL L := by sorry

alias «GlobalTheory».«ChainOnto».«CayleyOrd».«det_mem'» := P2M_GlobalTheory_ChainOnto_CayleyOrd_det_mem__611fc8049048

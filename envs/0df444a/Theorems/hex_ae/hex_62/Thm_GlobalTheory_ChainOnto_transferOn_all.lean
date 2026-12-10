-- Prove2me | Theorems.hex_ae.hex_62.Thm_GlobalTheory_ChainOnto_transferOn_all
-- name    : GlobalTheory.ChainOnto.transferOn_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:09:20.703842+00:00
-- url     : https://prove2.me/theorems/ae624ad8-088f-524a-8fb6-ec38a931cacf
-- title:
--   Chain Onto: transfer On all
-- statement:
--   The Chain Onto construction uses the transfer On all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SphericalParameterTransferAllFinitePlaces.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SphericalParameterTransferAllFinitePlaces.lean#L22-L26

import Mathlib
import Definitions.hex_91.hex_94.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TransferOn
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_63.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalTransferWeilPairingInertPlacesStatement
import Definitions.hex_64.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalParameterTransferSplitPlaceStatement
import Definitions.hex_ba.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalParameterTransferAllFinitePlaces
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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep
open GlobalTheory.FinZeta (Gv embV Kv VacFin IsLocKer KerU)
open GlobalTheory.SphTheta (IsStd CayleyRule intMat liftPar)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke IsCommensurated Tj SatU ordL Ov)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainOnto

theorem GlobalTheory.ChainOnto.transferOn_all : GlobalTheory.Hk3.HoweUnram → ∀ D : D7, TransferOn D fun _ => True := by sorry

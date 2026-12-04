-- Prove2me | Theorems.hex_6e.hex_1c.Thm_GlobalTheory_Grid_ArrT_IsLift_int_eq
-- name    : GlobalTheory.Grid.ArrT.IsLift.int_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:47:43.753174+00:00
-- url     : https://prove2.me/theorems/6e1c3296-3635-5dca-9516-09e25c93a58d
-- title:
--   Is Lift: int eq
-- statement:
--   The Is Lift construction uses the int eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/HermitianOrthogonalExtensionData.lean#L399-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/HermitianOrthogonalExtensionData.lean#L399-L401

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_fa.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HermitianOrthogonalExtensionData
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
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Grid
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (ε : Bool) {S T : Node D}
variable {ψ θ ε}

theorem GlobalTheory.Grid.ArrT.IsLift.int_eq {a : ArrT S T} {m : S.MeasDat} {f : WO S.V T.V → ℂ} {io : S.Cusp θ →ₗ[ℂ] T.Cusp θ}
    (h : a.IsLift ψ θ ε m f io) (F : S.Cusp θ) (P : Pol S T) (v : SmT S.M) :
    a.int m (fock ψ θ ε S T f P) (F.1 v) = (io F).1 (a.It P v) := by sorry

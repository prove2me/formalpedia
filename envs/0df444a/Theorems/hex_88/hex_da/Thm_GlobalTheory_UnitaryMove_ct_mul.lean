-- Prove2me | Theorems.hex_88.hex_da.Thm_GlobalTheory_UnitaryMove_ct_mul
-- name    : GlobalTheory.UnitaryMove.ct_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:28:51.777025+00:00
-- url     : https://prove2.me/theorems/88da6cab-8667-5655-8b20-f6df5bcc71e3
-- title:
--   Unitary Move: ct mul
-- statement:
--   The Unitary Move construction uses the ct mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaLiftIdempotentForm.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaLiftIdempotentForm.lean#L36-L37

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_32.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdLatEq
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_20.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIdempotentPlaceChartFiniteAdeles
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrime
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAdeleCMMemIntegralOfIdempotent
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_fe.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaLiftIdempotentForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.UnitaryMove
variable {A : Type} [CommRing A] {n : ℕ} (c : A →+* A)

theorem GlobalTheory.UnitaryMove.ct_mul (X Y : Matrix (Fin n) (Fin n) A) : ct c (X * Y) = ct c Y * ct c X := by sorry

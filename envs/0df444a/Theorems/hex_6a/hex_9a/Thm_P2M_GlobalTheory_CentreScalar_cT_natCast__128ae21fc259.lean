-- Prove2me | Theorems.hex_6a.hex_9a.Thm_P2M_GlobalTheory_CentreScalar_cT_natCast__128ae21fc259
-- name    : P2M_GlobalTheory_CentreScalar_cT_natCast__128ae21fc259
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T15:36:49.562482+00:00
-- url     : https://prove2.me/theorems/6a9afd45-3a03-5df9-ab21-ee2ae45fe968
-- title:
--   P2 M Global Theory Centre Scalar c T nat Cast  128ae21fc259: P2 M Global Theory Centre Scalar c T nat Cast  128ae21fc259
-- statement:
--   The P2 M Global Theory Centre Scalar c T nat Cast  128ae21fc259 construction uses the P2 M Global Theory Centre Scalar c T nat Cast  128ae21fc259 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CenterAdelicUnitaryGroupFinitePartScalar.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CenterAdelicUnitaryGroupFinitePartScalar.lean#L32-L37

import Mathlib
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_ed.hex_54.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Placed
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_94.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterAdelicUnitaryGroupFinitePartScalar
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MiS GlobalTheory.Core.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MiTop GlobalTheory.SeeSaw GlobalTheory.Fam ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory GlobalTheory.CentreScalar
open Matrix Formalism.UG
variable {E : Type} [Field E] [CharZero E] {n : Type} [Fintype n] [DecidableEq n]

theorem P2M_GlobalTheory_CentreScalar_cT_natCast__128ae21fc259 (σ : E →+* E) (N : ℕ) : cT σ (N : Matrix n n E) = N := by sorry

alias «GlobalTheory».«CentreScalar».«cT_natCast'» := P2M_GlobalTheory_CentreScalar_cT_natCast__128ae21fc259

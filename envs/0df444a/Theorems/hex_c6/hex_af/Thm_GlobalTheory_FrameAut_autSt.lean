-- Prove2me | Theorems.hex_c6.hex_af.Thm_GlobalTheory_FrameAut_autSt
-- name    : GlobalTheory.FrameAut.autSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T06:31:51.890762+00:00
-- url     : https://prove2.me/theorems/c6af4d05-4dc5-5dbb-9600-8931ec685a4b
-- title:
--   Frame Aut: aut St
-- statement:
--   The Frame Aut construction uses the aut St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphyFromSmallExponent.lean#L138-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphyFromSmallExponent.lean#L138-L139

import Mathlib
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_ef.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlaceBlockDecompositionStatement
import Definitions.hex_d4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlaceFiniteSetStatement
import Definitions.hex_69.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlaceBlockBoundStatement
import Definitions.hex_78.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSatakeSphericalVectorDefiniteUnitaryStatement
import Definitions.hex_39.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlacePrimeLocal
import Definitions.hex_19.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphyFromSmallExponent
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
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn
open Formalism.CohomologicalDescent.LogSmallConstantBounds (Par)
open Formalism.CohomologicalDescent.ShortWeightBounds (Wts)
open GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.FrameAut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameAut

theorem GlobalTheory.FrameAut.autSt : GlobalTheory.ExpTie.SmallSt → AutSt := by sorry

-- Prove2me | Theorems.hex_c4.hex_4a.Thm_GlobalTheory_ThK_ConeEuler_val_idemUnit_eq
-- name    : GlobalTheory.ThK.ConeEuler.val_idemUnit_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:44:09.250207+00:00
-- url     : https://prove2.me/theorems/c44ae9b1-699e-5aa1-8e0d-7115defac0c2
-- title:
--   Cone Euler: val idem Unit eq
-- statement:
--   The Cone Euler construction uses the val idem Unit eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitAtUnitArchOfMemIdelesAt.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitAtUnitArchOfMemIdelesAt.lean#L18-L20

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_d4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtUnitArchOfMemIdelesAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.ConeEuler.val_idemUnit_eq (ε : AF F) (hε : ε * ε = ε) (l : (AE F E)ˣ) :
    (idemUnit E ε hε l : AE F E) = 1 + ε • ((l : AE F E) - 1) := by sorry

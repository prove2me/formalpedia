-- Prove2me | Theorems.hex_a6.hex_b0.Thm_P2M_GlobalTheory_HalfIdem_pair_mul__81eb7c00fe00
-- name    : P2M_GlobalTheory_HalfIdem_pair_mul__81eb7c00fe00
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:04:47.307036+00:00
-- url     : https://prove2.me/theorems/a6b0a356-f6ef-529a-a710-7a3e0175be90
-- title:
--   P2 M Global Theory Half Idem pair mul  81eb7c00fe00: P2 M Global Theory Half Idem pair mul  81eb7c00fe00
-- statement:
--   The P2 M Global Theory Half Idem pair mul  81eb7c00fe00 construction uses the P2 M Global Theory Half Idem pair mul  81eb7c00fe00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlacesSelectingAdelicIdempotent.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlacesSelectingAdelicIdempotent.lean#L55-L56

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_5e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlacesSelectingAdelicIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HalfIdem
open GlobalTheory.SplitIdem
variable (F : Type) [Field F] [NumberField F]

theorem P2M_GlobalTheory_HalfIdem_pair_mul__81eb7c00fe00 (α : Af F) (b : AF F) : pairA F 0 α * b = pairA F 0 (α * sndA F b) := by sorry

alias «GlobalTheory».«HalfIdem».«pair_mul'» := P2M_GlobalTheory_HalfIdem_pair_mul__81eb7c00fe00

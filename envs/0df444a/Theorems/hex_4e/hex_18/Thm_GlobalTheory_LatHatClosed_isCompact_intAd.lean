-- Prove2me | Theorems.hex_4e.hex_18.Thm_GlobalTheory_LatHatClosed_isCompact_intAd
-- name    : GlobalTheory.LatHatClosed.isCompact_intAd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:33.480043+00:00
-- url     : https://prove2.me/theorems/4e186be5-6616-5e67-9d12-f09af4d73c11
-- title:
--   Lat Hat Closed: is Compact int Ad
-- statement:
--   The Lat Hat Closed construction uses the is Compact int Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedAdelicLatticeClosure.lean#L41-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedAdelicLatticeClosure.lean#L41-L52

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatHatClosed
open scoped TensorProduct RestrictedProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.AdelicU Topology
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.LatHatClosed.isCompact_intAd : IsCompact (intAd F : Set (AF F)) := by sorry

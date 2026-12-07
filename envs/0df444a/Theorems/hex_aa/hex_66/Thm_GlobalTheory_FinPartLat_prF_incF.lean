-- Prove2me | Theorems.hex_aa.hex_66.Thm_GlobalTheory_FinPartLat_prF_incF
-- name    : GlobalTheory.FinPartLat.prF_incF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:34:41.688494+00:00
-- url     : https://prove2.me/theorems/aa660e12-f9f3-533f-bed8-eafd17340d2f
-- title:
--   Fin Part Lat: pr F inc F
-- statement:
--   The Fin Part Lat construction uses the pr F inc F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCompletionStableBaseChange.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCompletionStableBaseChange.lean#L19-L24

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_eb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionStableBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.FinPartLat
open scoped TensorProduct Matrix
open IsDedekindDomain

theorem GlobalTheory.FinPartLat.prF_incF {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (t : Af F ⊗[F] E) :
    prF F E (incF F E t) = t := by sorry

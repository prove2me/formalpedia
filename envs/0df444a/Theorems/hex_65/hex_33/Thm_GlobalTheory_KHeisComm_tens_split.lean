-- Prove2me | Theorems.hex_65.hex_33.Thm_GlobalTheory_KHeisComm_tens_split
-- name    : GlobalTheory.KHeisComm.tens_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:00:13.048513+00:00
-- url     : https://prove2.me/theorems/6533dab5-dff9-5b9b-b64f-6dae0c79685d
-- title:
--   KHeis Comm: tens split
-- statement:
--   The KHeis Comm construction uses the tens split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactUnitaryMovesHeisenbergDerivative.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompactUnitaryMovesHeisenbergDerivative.lean#L22-L26

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolActs
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepresentationIntegralAction
import Definitions.hex_f4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchSchwartzDerivativeHeisenbergLine
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_4f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryMovesHeisenbergDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.KHeisComm
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.KHeisComm.tens_split {κ : Type} (φ : (κ → mixedEmbedding.mixedSpace F) → ℂ) (z : κ → mixedEmbedding.mixedSpace F) :
    tens (evI F) φ (GlobalTheory.ArchIsom.r0 F κ) (GlobalTheory.ArchIsom.splitEquiv F κ (z, 0)) = φ z := by sorry

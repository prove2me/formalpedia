-- Prove2me | Theorems.hex_a1.hex_5b.Thm_P2M_GlobalTheory_InertDetChr_piW__algebraMap_eaabd2cbb3e5
-- name    : P2M_GlobalTheory_InertDetChr_piW__algebraMap_eaabd2cbb3e5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:47:42.977785+00:00
-- url     : https://prove2.me/theorems/a15bacd6-2949-5d6e-b61c-4183df47617b
-- title:
--   P2 M Global Theory Inert Det Chr pi W  algebra Map eaabd2cbb3e5: P2 M Global Theory Inert Det Chr pi W  algebra Map eaabd2cbb3e5
-- statement:
--   The P2 M Global Theory Inert Det Chr pi W  algebra Map eaabd2cbb3e5 construction uses the P2 M Global Theory Inert Det Chr pi W  algebra Map eaabd2cbb3e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComparisonCharacterDetEqOneInertPlace.lean#L99-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComparisonCharacterDetEqOneInertPlace.lean#L99-L101

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterFinitePlaceComponentEqOfInert
import Definitions.hex_0b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonCharacterDetEqOneInertPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertDetChr
open GlobalTheory.LFun GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : Pl F} {w : HeightOneSpectrum (𝓞 E)} (h : w.under (𝓞 F) = v)

theorem P2M_GlobalTheory_InertDetChr_piW__algebraMap_eaabd2cbb3e5 (a : AF F) : piW' h (algebraMap (AF F) (AE F E) a) = complMap h (evFin F v a) := by sorry

alias «GlobalTheory».«InertDetChr».«piW'_algebraMap» := P2M_GlobalTheory_InertDetChr_piW__algebraMap_eaabd2cbb3e5

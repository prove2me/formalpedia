-- Prove2me | Theorems.hex_4a.hex_e7.Thm_GlobalTheory_SWQ_RatLattice_rat_injective
-- name    : GlobalTheory.SWQ.RatLattice.rat_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:44:48.568131+00:00
-- url     : https://prove2.me/theorems/4ae767f6-dae8-5d4e-8a42-7787ec59265f
-- title:
--   Rat Lattice: rat injective
-- statement:
--   The Rat Lattice construction uses the rat injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RationalVectorsAdelesFundamentalDomainMassOne.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RationalVectorsAdelesFundamentalDomainMassOne.lean#L34-L41

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_b5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.SWQ GlobalTheory.SWQ.RatLattice
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SWQ.RatLattice.rat_injective (N : ℕ) : Function.Injective (rat : (Fin N → F) → (Fin N → AF F)) := by sorry

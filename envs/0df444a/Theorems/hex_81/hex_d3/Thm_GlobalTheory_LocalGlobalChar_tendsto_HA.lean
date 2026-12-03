-- Prove2me | Theorems.hex_81.hex_d3.Thm_GlobalTheory_LocalGlobalChar_tendsto_HA
-- name    : GlobalTheory.LocalGlobalChar.tendsto_HA
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:59:57.036497+00:00
-- url     : https://prove2.me/theorems/81d302b1-24fc-5c72-9b31-7eb556d08fda
-- title:
--   Local Global Char: tendsto HA
-- statement:
--   The Local Global Char construction uses the tendsto HA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicCharacterTrivialOfLocal.lean#L129-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryAdelicCharacterTrivialOfLocal.lean#L129-L136

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalGlobalChar
open Filter Topology GlobalTheory.IdemSupport

theorem GlobalTheory.LocalGlobalChar.tendsto_HA {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
    [TopologicalSpace R] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {ι : Type} {l : Filter ι}
    {p : ι → HA R σ J} {g : HA R σ J}
    (h1 : Tendsto (fun i => (HA.mat R σ J (p i)).1) l (𝓝 (HA.mat R σ J g).1))
    (h2 : Tendsto (fun i => (HA.mat R σ J (p i)⁻¹).1) l (𝓝 (HA.mat R σ J g⁻¹).1)) : Tendsto p l (𝓝 g) := by sorry

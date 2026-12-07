-- Prove2me | Theorems.hex_a5.hex_0c.Thm_GlobalTheory_CompactOpenLattice_sum_left
-- name    : GlobalTheory.CompactOpenLattice.sum_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:02:46.777149+00:00
-- url     : https://prove2.me/theorems/a50c3f5a-d24f-5781-9c8a-1d22ae537cfd
-- title:
--   Compact Open Lattice: sum left
-- statement:
--   The Compact Open Lattice construction uses the sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntertwinerUniqueScalar.lean#L156-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntertwinerUniqueScalar.lean#L156-L168

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_2c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousOperatorLinear
import Definitions.hex_65.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergInnerPreserving
import Definitions.hex_48.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLinearOperatorL2Isometry
import Definitions.hex_bd.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntertwinerUniqueScalar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open scoped Matrix ENNReal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenLattice
open Filter Topology GlobalTheory.SchurLin ComplexConjugate
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable (Q : (V → ℂ) → (V → ℂ) → ℂ)

theorem GlobalTheory.CompactOpenLattice.sum_left (hadd : ∀ f ∈ SB V, ∀ f' ∈ SB V, ∀ g ∈ SB V, Q (f + f') g = Q f g + Q f' g)
    (hsmul : ∀ (c : ℂ), ∀ f ∈ SB V, ∀ g ∈ SB V, Q (c • f) g = c * Q f g)
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (k : ι → V → ℂ) (hk : ∀ i, k i ∈ SB V) {g : V → ℂ}
    (hg : g ∈ SB V) : Q (∑ i ∈ S, a i • k i) g = ∑ i ∈ S, a i * Q (k i) g := by sorry

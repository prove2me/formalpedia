-- Prove2me | Theorems.hex_a1.hex_7e.Thm_GlobalTheory_SkewSelfDualInert_exists_local_generator
-- name    : GlobalTheory.SkewSelfDualInert.exists_local_generator
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:06:28.659667+00:00
-- url     : https://prove2.me/theorems/a17e638e-7701-56f7-9919-924142adad40
-- title:
--   Skew Self Dual Inert: exists local generator
-- statement:
--   The Skew Self Dual Inert construction uses the exists local generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSkewScalarSelfDualAtPlace.lean#L48-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSkewScalarSelfDualAtPlace.lean#L48-L64

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSplitOrInert
import Definitions.hex_24.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerAddConjEqOneUnramifiedCm
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSkewHermitianSelfDualLatticeSpace
import Definitions.hex_0f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewScalarSelfDualAtPlace
import Theorems.hex_25.hex_3d.Thm_GlobalTheory_Frames_exists_local_generator
import Theorems.hex_4a.hex_ab.Thm_GlobalTheory_IdealIdele_exists_local_generator
import Theorems.hex_51.hex_2c.Thm_GlobalTheory_PicAffineSpace_exists_local_generator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SkewSelfDualInert
open Formalism.UG
open scoped nonZeroDivisors

theorem GlobalTheory.SkewSelfDualInert.exists_local_generator : ∀ (R : Type) [CommRing R] [IsDedekindDomain R] (I p : Ideal R), I ≠ ⊥ → p ≠ ⊤ →
    ∃ g ∈ I, g ≠ 0 ∧ ∃ s : R, s ∉ p ∧ ∀ x ∈ I, s * x ∈ Ideal.span {g} := by sorry

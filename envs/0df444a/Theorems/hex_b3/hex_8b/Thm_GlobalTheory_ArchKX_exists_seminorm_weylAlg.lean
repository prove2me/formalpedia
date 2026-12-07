-- Prove2me | Theorems.hex_b3.hex_8b.Thm_GlobalTheory_ArchKX_exists_seminorm_weylAlg
-- name    : GlobalTheory.ArchKX.exists_seminorm_weylAlg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:46:35.809485+00:00
-- url     : https://prove2.me/theorems/b38b12ec-3c4f-5289-a0f8-0b734a99415e
-- title:
--   Arch KX: exists seminorm weyl Alg
-- statement:
--   The Arch KX construction uses the exists seminorm weyl Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeminormWeylAlg.lean#L34-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeminormWeylAlg.lean#L34-L70

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanWeilOperatorIntertwinesSchroedinger
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedLineDerivMemWeylAlg
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_e4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfLieIntertwineL2
import Definitions.hex_fc.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearModelArchimedeanSchroedingerStandard
import Definitions.hex_4d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivedActionIntertwinesOfGroup
import Definitions.hex_4d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralSqCompContinuousLinearEquivMixedSpace
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCompact
import Definitions.hex_58.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsInf
import Definitions.hex_60.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralActsEqVolume
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeminormWeylAlg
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchUniq
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchKX
open GlobalTheory.RealWeil

theorem GlobalTheory.ArchKX.exists_seminorm_weylAlg {l : Type} [Fintype l] (M : ℝ) {B : Sch l →L[ℂ] Sch l} (hB : B ∈ weylAlg l) :
    ∃ q : Seminorm ℂ (Sch l), Continuous q ∧ ∀ A', IsBddIntertwiner M A' → ∀ f, ‖schwartzToL2 l (B (A' f))‖ ≤ q f := by sorry

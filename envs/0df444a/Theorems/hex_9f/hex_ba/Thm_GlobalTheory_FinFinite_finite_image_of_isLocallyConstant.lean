-- Prove2me | Theorems.hex_9f.hex_ba.Thm_GlobalTheory_FinFinite_finite_image_of_isLocallyConstant
-- name    : GlobalTheory.FinFinite.finite_image_of_isLocallyConstant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:34:25.444743+00:00
-- url     : https://prove2.me/theorems/9fbad2aa-eff8-453f-bd13-2382c6fbb508
-- title:
--   Fin Finite: finite image of is Locally Constant
-- statement:
--   The Fin Finite construction uses the finite image of is Locally Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeASchwartzTripleSecond.lean#L18-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeASchwartzTripleSecond.lean#L18-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_46.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensEqZero
import Definitions.hex_32.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBlockVanishing
import Definitions.hex_90.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleSecond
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FinFinite
open GlobalTheory.HeisSchA

theorem GlobalTheory.FinFinite.finite_image_of_isLocallyConstant {P Z Y : Type} [TopologicalSpace P] [TopologicalSpace Z] [Zero Y]
    (Φ : P → Z → Y) (hΦ : IsLocallyConstant fun q : P × Z => Φ q.1 q.2) {K : Set P} (hK : IsCompact K)
    {C : Set Z} (hC : IsCompact C) (h0 : ∀ p ∈ K, ∀ z ∉ C, Φ p z = 0) : (Φ '' K).Finite := by sorry

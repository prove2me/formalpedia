-- Prove2me | Theorems.hex_84.hex_24.Thm_GlobalTheory_MixW_UnipHeis_schr_schr
-- name    : GlobalTheory.MixW.UnipHeis.schr_schr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:50:54.196659+00:00
-- url     : https://prove2.me/theorems/8424a946-c6a5-59c4-a682-ed4773d56e36
-- title:
--   Unip Heis: schr schr
-- statement:
--   The Unip Heis construction uses the schr schr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensEqZero.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HTensEqZero.lean#L13-L23

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_46.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensEqZero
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
open GlobalTheory GlobalTheory.MixW GlobalTheory.MixW.UnipHeis

theorem GlobalTheory.MixW.UnipHeis.schr_schr {R : Type} [CommRing R] [Invertible (2 : R)] (ψ : AddChar R ℂ) {κ : Type} [Fintype κ]
    (a b : (κ → R) × (κ → R)) (h : a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2) (φ : (κ → R) → ℂ) :
    schr ψ a (schr ψ b φ) = schr ψ (a + b) φ := by sorry

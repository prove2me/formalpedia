-- Prove2me | Theorems.hex_56.hex_56.Thm_GlobalTheory_SBTransl_exists_mulInt_invariant
-- name    : GlobalTheory.SBTransl.exists_mulInt_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:58:51.874486+00:00
-- url     : https://prove2.me/theorems/5656a20c-3650-5e70-9689-79e407c49be0
-- title:
--   SBTransl: exists mul Int invariant
-- statement:
--   The SBTransl construction uses the exists mul Int invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatInvariantUnderIntegralLattice.lean#L96-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatInvariantUnderIntegralLattice.lean#L96-L106

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_08.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulIntSingle
import Definitions.hex_a7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatInvariantUnderIntegralLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDenom
open scoped TensorProduct NNReal Matrix
open GlobalTheory GlobalTheory.SBTransl

theorem GlobalTheory.SBTransl.exists_mulInt_invariant {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
    (g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ) (hg : g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F)) :
    ∃ m : ℕ, 0 < m ∧ ∀ a : κ → AF F, IsMulInt F m a → ∀ x : κ → FiniteAdeleRing (𝓞 F) F,
      g (x + fun i => (a i).2) = g x := by sorry

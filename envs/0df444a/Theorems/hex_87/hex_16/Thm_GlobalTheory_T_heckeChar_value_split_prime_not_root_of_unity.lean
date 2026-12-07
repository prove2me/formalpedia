-- Prove2me | Theorems.hex_87.hex_16.Thm_GlobalTheory_T_heckeChar_value_split_prime_not_root_of_unity
-- name    : GlobalTheory.T.heckeChar_value_split_prime_not_root_of_unity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:05:27.324003+00:00
-- url     : https://prove2.me/theorems/871627e1-23ba-5b9c-93bb-dd11242708f0
-- title:
--   T: hecke Char value split prime not root of unity
-- statement:
--   The T construction uses the hecke Char value split prime not root of unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeckeCharValueSplitPrimeNotRootOfUnityStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeckeCharValueSplitPrimeNotRootOfUnityStatement.lean#L12-L13

import Mathlib
import Definitions.hex_b3.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeCharValueSplitPrimeNotRootOfUnity
import Definitions.hex_72.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ParBoundW
import Definitions.hex_b8.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IteratedLiftChains
import Definitions.hex_97.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeCharValueSplitPrimeNotRootOfUnityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeChar_value_split_prime_not_root_of_unity : ∀ (D : D7) (χ : (AE D)ˣ →* Circle), IsHeckeChar D χ → (∀ τ : D.what₂.Tau, ∃ a : ℚ, a ≠ 0 ∧ HasInfExp D χ τ a) → ∀ p : ℕ, GlobalTheory.IndefiniteRowSideFullHecke.IteratedLiftChains.SplitsCompletely D p → ∀ w : HeightOneSpectrum (𝓞 D.host.E), (p : 𝓞 D.host.E) ∈ w.asIdeal → GlobalTheory.LFun.UnrAt χ w → ¬ IsOfFinOrder (GlobalTheory.LFun.val (F := D.host.F) χ w) := by sorry

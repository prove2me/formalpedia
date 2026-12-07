-- Prove2me | Theorems.hex_82.hex_e1.Thm_GlobalTheory_FockLowWt_support_unmixed
-- name    : GlobalTheory.FockLowWt.support_unmixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:44:35.865074+00:00
-- url     : https://prove2.me/theorems/82e129fd-5e3e-5256-b1af-e52532eb4c67
-- title:
--   Fock Low Wt: support unmixed
-- statement:
--   The Fock Low Wt construction uses the support unmixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowIrreducibleEigenspaceSup.lean#L42-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowIrreducibleEigenspaceSup.lean#L42-L104

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBound
import Definitions.hex_9b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleEigenspaceSup
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FockLowWt
open MvPolynomial Formalism.BasicNotions.TH

theorem GlobalTheory.FockLowWt.support_unmixed {P Q R S : ℕ} (x : ℚ) (k k' : ℕ) (hk : x - cPair R S = k)
    (hk' : x + cPair R S = k') (f : Pol P Q R S) (hf : f ∈ GlobalTheory.KFixIrr.lowOne P Q R S x (P * k + Q * k'))
    (α : Ln P Q R S →₀ ℕ) (hα : coeff α f ≠ 0) :
    (∀ (i : Fin P) (c : Fin S), α (Sum.inl i, Sum.inr c) = 0) ∧
      ∀ (j : Fin Q) (c : Fin R), α (Sum.inr j, Sum.inl c) = 0 := by sorry

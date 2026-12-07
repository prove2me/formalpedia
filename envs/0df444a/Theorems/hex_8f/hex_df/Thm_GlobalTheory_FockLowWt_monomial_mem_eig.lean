-- Prove2me | Theorems.hex_8f.hex_df.Thm_GlobalTheory_FockLowWt_monomial_mem_eig
-- name    : GlobalTheory.FockLowWt.monomial_mem_eig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:42:55.18501+00:00
-- url     : https://prove2.me/theorems/8fdf4dfe-7322-536d-bb8a-2968d1790ecd
-- title:
--   Fock Low Wt: monomial mem eig
-- statement:
--   The Fock Low Wt construction uses the monomial mem eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowIrreducibleEigenspaceSup.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowIrreducibleEigenspaceSup.lean#L18-L40

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBound
import Definitions.hex_9b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleEigenspaceSup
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

theorem GlobalTheory.FockLowWt.monomial_mem_eig {P Q R S : ℕ} (α : Ln P Q R S →₀ ℕ)
    (h1 : ∀ (i : Fin P) (c : Fin S), α (Sum.inl i, Sum.inr c) = 0)
    (h2 : ∀ (j : Fin Q) (c : Fin R), α (Sum.inr j, Sum.inl c) = 0) (r : Fin R) (s : Fin S) :
    (monomial α 1 : Pol P Q R S) ∈
      Module.End.eigenspace (fockAct2 P Q R S (Eab (.inl r) (.inl r)))
          (((P : ℂ) - Q) / 2 + ((∑ i : Fin P, α (Sum.inl i, Sum.inl r) : ℕ) : ℂ)) ⊓
        Module.End.eigenspace (fockAct2 P Q R S (Eab (.inr s) (.inr s)))
          (-(((P : ℂ) - Q) / 2) + ((∑ j : Fin Q, α (Sum.inr j, Sum.inr s) : ℕ) : ℂ)) := by sorry

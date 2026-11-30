-- Prove2me | Theorems.hex_ac.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Fl_norm_det_le_pow_card_of_ultrametric
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.norm_det_le_pow_card_of_ultrametric
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:55:28.789411+00:00
-- url     : https://prove2.me/theorems/acb32777-f4a7-4dcd-93e6-4421340eec9c
-- title:
--   Fl: norm det le pow card of ultrametric
-- statement:
--   The Fl construction uses the norm det le pow card of ultrametric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/UltrametricDetNormLe.lean#L8-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/UltrametricDetNormLe.lean#L8-L26

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_c3.hex_94.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl

theorem GlobalTheory.CompanionTheory.Ar.Fl.norm_det_le_pow_card_of_ultrametric :
    ∀ (A : Type) [NormedField A] [IsUltrametricDist A] (I : Type) [Fintype I] [DecidableEq I]
      (M : Matrix I I A) (r : ℝ), 0 ≤ r → (∀ a b, ‖M a b‖ ≤ r) →
      ‖M.det‖ ≤ r ^ Fintype.card I := by sorry

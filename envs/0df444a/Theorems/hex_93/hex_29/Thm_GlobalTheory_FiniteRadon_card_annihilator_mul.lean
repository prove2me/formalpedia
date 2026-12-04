-- Prove2me | Theorems.hex_93.hex_29.Thm_GlobalTheory_FiniteRadon_card_annihilator_mul
-- name    : GlobalTheory.FiniteRadon.card_annihilator_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:47:05.414343+00:00
-- url     : https://prove2.me/theorems/932960f4-c701-5f43-bb19-c9f958e499dc
-- title:
--   Finite Radon: card annihilator mul
-- statement:
--   The Finite Radon construction uses the card annihilator mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfAffineHyperplaneLineSums.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfAffineHyperplaneLineSums.lean#L10-L27

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_43.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfAffineHyperplaneLineSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.FiniteRadon
open Classical

theorem GlobalTheory.FiniteRadon.card_annihilator_mul (k W : Type) [Field k] [Fintype k] [AddCommGroup W] [Module k W]
    [Fintype (Module.Dual k W)] (y : W) (hy : y ≠ 0) :
    Fintype.card k * (Finset.univ.filter (fun g : Module.Dual k W => g y = 0)).card
      = Fintype.card (Module.Dual k W) := by sorry

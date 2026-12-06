-- Prove2me | Theorems.hex_59.hex_d2.Thm_GlobalTheory_GaussModulus_exists_int_witness
-- name    : GlobalTheory.GaussModulus.exists_int_witness
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:55:12.658485+00:00
-- url     : https://prove2.me/theorems/59d2668a-4f01-5965-b2ba-94463fd7d679
-- title:
--   Gauss Modulus: exists int witness
-- statement:
--   The Gauss Modulus construction uses the exists int witness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntWitness.lean#L12-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntWitness.lean#L12-L68

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_ae.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKCongr
import Definitions.hex_15.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntWitness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps GlobalTheory.GaussModulus
open Formalism.L2.Host (atFin IsUnitAt)
open GlobalTheory GlobalTheory.GaussModulus

theorem GlobalTheory.GaussModulus.exists_int_witness {E : Type} [Field E] [NumberField E] (χ : HChar E) (w : HeightOneSpectrum (𝓞 E)) (a : ℕ)
    (ha : a ≠ 0) (hE : ExpAt χ w a) :
    ∃ (y : 𝓞 E) (u : Eˣ), (u : E) = y ∧ y ∉ w.asIdeal ∧ y - 1 ∈ w.asIdeal ^ (a - 1) ∧ χ.locK w u ≠ 1 := by sorry

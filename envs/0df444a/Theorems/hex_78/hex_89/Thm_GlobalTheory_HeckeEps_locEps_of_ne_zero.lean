-- Prove2me | Theorems.hex_78.hex_89.Thm_GlobalTheory_HeckeEps_locEps_of_ne_zero
-- name    : GlobalTheory.HeckeEps.locEps_of_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:04:19.628925+00:00
-- url     : https://prove2.me/theorems/7889fe47-3805-5672-996f-be05504436b9
-- title:
--   Hecke Eps: loc Eps of ne zero
-- statement:
--   The Hecke Eps construction uses the loc Eps of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/HeckeTateFunctionalEquationCM.lean#L177-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/HeckeTateFunctionalEquationCM.lean#L177-L182

import Mathlib
import Definitions.hex_2d.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CompletedLStripBounds
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBase
import Definitions.hex_61.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualLatticeDifferentIndex
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (AF psiV)
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
open GlobalTheory GlobalTheory.HeckeEps
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.HeckeEps.locEps_of_ne_zero {χ : HChar E} {w : HeightOneSpectrum (𝓞 E)} {a : ℕ} (ha : a ≠ 0) (hχ : LevelLe χ w a) {c : Eˣ}
    (hc : w.valuation E (c : E) = WithZero.exp (-((a + diffExp w : ℕ) : ℤ))) (s : ℂ) :
    locEps χ w a s = ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) ^ (-s * ((a + diffExp w : ℕ) : ℂ)) *
      ((Ideal.absNorm w.asIdeal : ℕ) : ℂ) ^ ((diffExp w : ℂ) / 2) * (((χ.locK w c : ℂˣ) : ℂ) * gaussSumAt χ w a c) := by sorry

-- Prove2me | Theorems.hex_7c.hex_8f.Thm_GlobalTheory_DatumLaw_extendByZeroOffSubset_mul_left_of_mem_lattice
-- name    : GlobalTheory.DatumLaw.extendByZeroOffSubset_mul_left_of_mem_lattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:21:48.549873+00:00
-- url     : https://prove2.me/theorems/7c8f0809-6f3f-556d-a1e0-0d7cb1f63bfa
-- title:
--   Datum Law: extend By Zero Off Subset mul left of mem lattice
-- statement:
--   The Datum Law construction uses the extend By Zero Off Subset mul left of mem lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L181-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L181-L185

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {κ : Type} [CommRing κ]
variable {k rS r t a : ℕ} {A B C : ℕ → ℕ → κ}
variable {K : Type} [Field K]

theorem GlobalTheory.DatumLaw.extendByZeroOffSubset_mul_left_of_mem_lattice (χ : κˣ →* Kˣ) (a : κ) : ext0 χ⁻¹ a = (ext0 χ a)⁻¹ := by sorry

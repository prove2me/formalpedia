-- Prove2me | Theorems.hex_d2.hex_76.Thm_GlobalTheory_SymLevelDatum_norm_addChar
-- name    : GlobalTheory.SymLevelDatum.norm_addChar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:25:45.492175+00:00
-- url     : https://prove2.me/theorems/d2769c73-24b0-5588-ab43-e652343839d1
-- title:
--   Sym Level Datum: norm add Char
-- statement:
--   The Sym Level Datum construction uses the norm add Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricLevelTypePrimeDatumLocallySmall.lean#L190-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricLevelTypePrimeDatumLocallySmall.lean#L190-L192

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLevelTypePrimeDatumLocallySmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory
open GlobalTheory.SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
variable {K : Type} [Field K]
omit [StarRing E]

theorem GlobalTheory.SymLevelDatum.norm_addChar (σ : K →+* ℂ) (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (a : 𝓞 E ⧸ P.asIdeal) : ‖σ (ψ a)‖ = 1 := by sorry

-- Prove2me | Theorems.hex_74.hex_e6.Thm_GlobalTheory_DatumLaw_phiAt_source
-- name    : GlobalTheory.DatumLaw.phiAt_source
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:21:30.080512+00:00
-- url     : https://prove2.me/theorems/74e66425-c068-5258-9a6c-d8433b2f7799
-- title:
--   Datum Law: phi At source
-- statement:
--   The Datum Law construction uses the phi At source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L819-L837
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L819-L837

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu))

theorem GlobalTheory.DatumLaw.phiAt_source (sharp : Bool) {i : ℕ} (hi : i + 2 ≤ R.m) (P : rowSG Pr sel mu) {g : AutY X R i}
    (hg : g ∈ Jat (Pr := Pr) sharp i P.1) (x : HomE X.E (R.N i + cOf R i) (R.N (i + 1) + cOf R (i + 1))) :
    PhiAt Ch mu sharp i P.1 (x ∘ₗ g.toLinearMap) * muAt Ch sel mu cst i P ((LinearEquiv.det g : X.Eˣ) : X.E) =
      lamRow Ch mu sharp i P.1 g.toLinearMap * PhiAt Ch mu sharp i P.1 x := by sorry

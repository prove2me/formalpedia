-- Prove2me | Theorems.hex_68.hex_9b.Thm_GlobalTheory_DatumLaw_dB_mul
-- name    : GlobalTheory.DatumLaw.dB_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:44:54.821881+00:00
-- url     : https://prove2.me/theorems/689b7162-50e5-5609-8155-2da5425b87da
-- title:
--   Datum Law: d B mul
-- statement:
--   The Datum Law construction uses the d B mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L23-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L23-L45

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

theorem GlobalTheory.DatumLaw.dB_mul {n a t : ℕ} (hn : a + t ≤ n) {A B C : ℕ → ℕ → κ}
    (hA : ∀ u l, u < t → l < a → A (a + u) l = 0)
    (hB : ∀ u l, u < t → a + t ≤ l → l < n → B l (a + u) = 0)
    (hC : ∀ u u', u < t → u' < t → C (a + u) (a + u') = ∑ l ∈ Finset.range n, A (a + u) l * B l (a + u')) :
    dB C a t = dB A a t * dB B a t := by sorry

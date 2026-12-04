-- Prove2me | Theorems.hex_89.hex_fb.Thm_GlobalTheory_CharValCompare_hasVal_iff
-- name    : GlobalTheory.CharValCompare.hasVal_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:45:49.733728+00:00
-- url     : https://prove2.me/theorems/89fb2dcc-221f-5623-9e92-6d7fc514f6b4
-- title:
--   Char Val Compare: has Val iff
-- statement:
--   The Char Val Compare construction uses the has Val iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormOneDetIdealTransportedLattice.lean#L155-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormOneDetIdealTransportedLattice.lean#L155-L158

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)

theorem GlobalTheory.CharValCompare.hasVal_iff [StarRing K] (w : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime) (h : ((p : ℕ) : 𝓞 K) ∈ w.asIdeal) (k : K) (r : ℚ) :
    ScalarCharacterTwist.HasVal_vp σ w (σ k) r ↔ k ≠ 0 ∧ CharacterValuation.val_vp w p k = r := by sorry

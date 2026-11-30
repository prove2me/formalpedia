-- Prove2me | Theorems.hex_7e.hex_a8.Thm_GlobalTheory_SS_Dil_gr_add
-- name    : GlobalTheory.SS.Dil.gr_add
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:49:09.259215+00:00
-- url     : https://prove2.me/theorems/7ea8065f-62f1-4008-829b-406ea93cd3bf
-- title:
--   Dil: gr add
-- statement:
--   The Dil construction uses the gr add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/UnramifiedIdealLocusCharacterization.lean#L92-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/UnramifiedIdealLocusCharacterization.lean#L92-L93

import Mathlib
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_88.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_Imports
import Definitions.hex_2f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnramifiedIdealLocusCharacterization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.Dil
variable {R S : Type} {n : ℕ} [CommRing R] [CommRing S] (σ : MvPolynomial (Fin n) R →+* S)

theorem GlobalTheory.SS.Dil.gr_add (x y) : gr σ (x + y) = gr σ x + gr σ y := by sorry

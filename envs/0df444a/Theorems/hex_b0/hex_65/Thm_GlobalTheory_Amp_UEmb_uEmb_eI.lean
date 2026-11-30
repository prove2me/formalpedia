-- Prove2me | Theorems.hex_b0.hex_65.Thm_GlobalTheory_Amp_UEmb_uEmb_eI
-- name    : GlobalTheory.Amp.UEmb.uEmb_eI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:13:40.52244+00:00
-- url     : https://prove2.me/theorems/b0652549-4ba6-563e-89a8-4887ed7b74a2
-- title:
--   UEmb: u Emb e I
-- statement:
--   The UEmb construction uses the u Emb e I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicLeviEmbeddingHomomorphismProperties.lean#L308-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicLeviEmbeddingHomomorphismProperties.lean#L308-L311

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.UEmb
variable {k r : ℕ} (u : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (m n : Fin (k + 1))

theorem GlobalTheory.Amp.UEmb.uEmb_eI : uEmb k r u *ᵥ bvec (eI k r b) = ∑ a, u a b • bvec (eI k r a) := by sorry

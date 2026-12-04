-- Prove2me | Theorems.hex_ce.hex_73.Thm_GlobalTheory_Proof_datum_support_div_lattice_interior_smul_mem_of_frames
-- name    : GlobalTheory.Proof.datum_support_div_lattice_interior.smul_mem_of_frames
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:55:47.944565+00:00
-- url     : https://prove2.me/theorems/ce73e983-46ba-503e-ae15-5f4148b8c816
-- title:
--   datum support div lattice interior: smul mem of frames
-- statement:
--   The datum support div lattice interior construction uses the smul mem of frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumSupportDivLatticeInterior.lean#L17-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DatumSupportDivLatticeInterior.lean#L17-L37

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.datum_support_div_lattice_interior
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.Proof.datum_support_div_lattice_interior.smul_mem_of_frames {a b : ℕ} (P : HeightOneSpectrum (𝓞 E)) (M : Submodule (𝓞 E) (Sp E a))
    (M' : Submodule (𝓞 E) (Sp E b)) (f : Sp E a ≃ₗ[E] Sp E a) (f' : Sp E b ≃ₗ[E] Sp E b)
    (hf : ∀ x, f x ∈ M ↔ x ∈ stdAt E a P) (hf' : ∀ x, f' x ∈ M' ↔ x ∈ stdAt E b P)
    (x : HomE E a b) (c : E) (h : ∀ s l, IntAt P (c * inFr f f' x (Pi.single s 1) l)) :
    ∀ y ∈ M, c • x y ∈ M' := by sorry

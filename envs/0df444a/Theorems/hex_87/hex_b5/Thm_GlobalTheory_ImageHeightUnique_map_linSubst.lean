-- Prove2me | Theorems.hex_87.hex_b5.Thm_GlobalTheory_ImageHeightUnique_map_linSubst
-- name    : GlobalTheory.ImageHeightUnique.map_linSubst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:15:06.18871+00:00
-- url     : https://prove2.me/theorems/87b5a1cf-2767-55a3-8546-8d313bf3fa98
-- title:
--   Image Height Unique: map lin Subst
-- statement:
--   The Image Height Unique construction uses the map lin Subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsImageHeightUnique.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsImageHeightUnique.lean#L17-L26

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
import Definitions.hex_4d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsImageHeightUnique
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField Module GlobalTheory.ChowHt GlobalTheory.CompHt
open GlobalTheory GlobalTheory.ImageHeightUnique
set_option autoImplicit false
open MvPolynomial NumberField Module
open scoped Matrix

theorem GlobalTheory.ImageHeightUnique.map_linSubst {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {B N n : ℕ} (M : Matrix (Fin N) (Fin n) R)
    (f : MvPolynomial (Fin B × Fin N) R) :
    MvPolynomial.map φ (_root_.GlobalTheory.ChowHt.linSubst M f) = _root_.GlobalTheory.ChowHt.linSubst (M.map φ) (MvPolynomial.map φ f) := by sorry

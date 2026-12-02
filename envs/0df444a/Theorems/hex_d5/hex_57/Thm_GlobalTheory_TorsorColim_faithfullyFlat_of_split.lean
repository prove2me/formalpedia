-- Prove2me | Theorems.hex_d5.hex_57.Thm_GlobalTheory_TorsorColim_faithfullyFlat_of_split
-- name    : GlobalTheory.TorsorColim.faithfullyFlat_of_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:42:17.315933+00:00
-- url     : https://prove2.me/theorems/d557cbd4-e495-5e2e-acd2-4415e073f2fd
-- title:
--   Torsor Colim: faithfully Flat of split
-- statement:
--   The Torsor Colim construction uses the faithfully Flat of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZmodTorsorModelOfFilteredColimit.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZmodTorsorModelOfFilteredColimit.lean#L16-L29

import Mathlib
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFibMapAlgebraMap
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePresentationModelOfIsColimitStatement
import Definitions.hex_63.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZmodActionModelOfIsColimitFilteredStatement
import Definitions.hex_27.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyFiniteBaseChangeFilteredColimitStatement
import Definitions.hex_5c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveEventuallyFilteredColimitAlgebraStatement
import Definitions.hex_9f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLateSplitOfFilteredColimitStatement
import Definitions.hex_6b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyZmodTorsorGaloisProductMapBijectiveColStatement
import Definitions.hex_4f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSplittingUnitFaithfullyFlatStatement
import Definitions.hex_de.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZmodTorsorModelOfFilteredColimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
open GlobalTheory GlobalTheory.TorsorColim

theorem GlobalTheory.TorsorColim.faithfullyFlat_of_split : ∀ (R D : Type) [CommRing R] [CommRing D] [Algebra R D], Module.Projective R D →
    (∃ τ : D →ₗ[R] R, τ 1 = 1) → Module.FaithfullyFlat R D := by sorry

-- Prove2me | Theorems.hex_c8.hex_c0.Thm_GlobalTheory_LfpDescent_ringHom_finitePresentation
-- name    : GlobalTheory.LfpDescent.ringHom_finitePresentation
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:12:46.915802+00:00
-- url     : https://prove2.me/theorems/c8c000f3-f0a3-5d5b-b96d-074dfedeeb6f
-- title:
--   Lfp Descent: ring Hom finite Presentation
-- statement:
--   The Lfp Descent construction uses the ring Hom finite Presentation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyFinitePresentationOfEtaleCover.lean#L72-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyFinitePresentationOfEtaleCover.lean#L72-L82

import Mathlib
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_a9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyFinitePresentationOfEtaleCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.LfpDescent

theorem GlobalTheory.LfpDescent.ringHom_finitePresentation {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (hf : f.Finite) (hgf : (g.comp f).Finite)
    (hgfp : (g.comp f).FinitePresentation) (hg : g.FaithfullyFlat) : f.FinitePresentation := by sorry

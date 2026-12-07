-- Prove2me | Theorems.hex_57.hex_e8.Thm_GlobalTheory_GlEmbed_JR_inv_mul
-- name    : GlobalTheory.GlEmbed.JR_inv_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:00:21.223314+00:00
-- url     : https://prove2.me/theorems/57e8354c-611e-5cb7-8bfb-47d96733d236
-- title:
--   Gl Embed: JR inv mul
-- statement:
--   The Gl Embed construction uses the JR inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis.lean#L208-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis.lean#L208-L210

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GlEmbed
variable {D : D7}

theorem GlobalTheory.GlEmbed.JR_inv_mul (S : HSp D) (h : IsUnit S.gram.det) :
    (S.gram⁻¹).map (incA D) * S.gram.map (incA D) = 1 := by sorry

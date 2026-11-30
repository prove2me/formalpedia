-- Prove2me | Theorems.hex_ac.hex_81.Thm_GlobalTheory_CompanionTheory_FrameCasimir_atEmb_embedding
-- name    : GlobalTheory.CompanionTheory.FrameCasimir.atEmb_embedding
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:36:41.204344+00:00
-- url     : https://prove2.me/theorems/ac810ab1-0c88-52f0-8265-d8eddfc45b4f
-- title:
--   Frame Casimir: at Emb embedding
-- statement:
--   The Frame Casimir construction uses the at Emb embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapSingleAtEmb.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapSingleAtEmb.lean#L36-L40

import Mathlib
import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_da.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapSingleAtEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL PositivityTheory.Rg.Cz
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrameCasimir

theorem GlobalTheory.CompanionTheory.FrameCasimir.atEmb_embedding {E : Type} [Field E] (v : InfinitePlace E) (z : ℂ) :
    atEmb v.embedding z = (Pi.single v z : Cinf E) := by sorry

-- Prove2me | Theorems.hex_bf.hex_ed.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_det_frame_embedding
-- name    : GlobalTheory.CompanionTheory.PlaneSA.OfTwo.det_frame_embedding
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:22:01.034175+00:00
-- url     : https://prove2.me/theorems/bfed2ea2-2d9c-585a-ab16-e2c84f7f7b7a
-- title:
--   Of Two: det frame embedding
-- statement:
--   The Of Two construction uses the det frame embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeFrameEmbedding.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeFrameEmbedding.lean#L49-L53

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_7f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeFrameEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.OfTwo
variable {S : Type} [CommRing S] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem GlobalTheory.CompanionTheory.PlaneSA.OfTwo.det_frame_embedding {V : Matrix m n S} {P : Matrix n m S} (h : P * V = 1) (x : Matrix n n S) :
    (emb0 V P x).det = x.det := by sorry

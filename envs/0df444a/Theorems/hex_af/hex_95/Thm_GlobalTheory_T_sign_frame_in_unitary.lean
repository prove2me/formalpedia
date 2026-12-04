-- Prove2me | Theorems.hex_af.hex_95.Thm_GlobalTheory_T_sign_frame_in_unitary
-- name    : GlobalTheory.T.sign_frame_in_unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:39:57.551783+00:00
-- url     : https://prove2.me/theorems/af95c1bb-49e7-5e60-a71f-fa84d8129ad1
-- title:
--   T: sign frame in unitary
-- statement:
--   The T construction uses the sign frame in unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SignFrameInUnitaryStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SignFrameInUnitaryStatement.lean#L10-L11

import Mathlib
import Definitions.hex_32.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameInUnitary
import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
import Definitions.hex_93.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightAtRealPlaceLeOne
import Definitions.hex_96.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameInUnitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sign_frame_in_unitary : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (w : InfinitePlace F) (τ : EmbOver E w) (ε : Fin n → Bool) (b : GL (Fin n) (w.Completion ⊗[F] E)), IsSignFrame σ J ε b → ∀ g : GArch σ J w, IsInU ε (inFrame σ J τ b g) := by sorry

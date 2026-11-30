-- Prove2me | Theorems.hex_d9.hex_76.Thm_GlobalTheory_DeRhamSplit_evalEmb_bijective
-- name    : GlobalTheory.DeRhamSplit.evalEmb_bijective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T17:52:56.719449+00:00
-- url     : https://prove2.me/theorems/d9767578-b51a-52e5-9c82-6672e967b592
-- title:
--   De Rham Split: eval Emb bijective
-- statement:
--   The De Rham Split construction uses the eval Emb bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankDdRFinsum.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FinrankDdRFinsum.lean#L24-L39

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DeRhamSplit
open Module TensorProduct
variable {F K L M : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
  [AddCommGroup M] [Module L M] [Module F M] [IsScalarTower F L M]

theorem GlobalTheory.DeRhamSplit.evalEmb_bijective [FiniteDimensional F K]
    (hcard : Fintype.card (K →ₐ[F] L) = finrank F K) : Function.Bijective (evalEmb F K L) := by sorry

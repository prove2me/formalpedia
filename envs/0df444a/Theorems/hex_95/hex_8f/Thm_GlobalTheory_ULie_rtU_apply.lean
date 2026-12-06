-- Prove2me | Theorems.hex_95.hex_8f.Thm_GlobalTheory_ULie_rtU_apply
-- name    : GlobalTheory.ULie.rtU_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:23:39.885281+00:00
-- url     : https://prove2.me/theorems/958fe82c-f156-52cf-a400-f13f7f4ef5b8
-- title:
--   ULie: rt U apply
-- statement:
--   The ULie construction uses the rt U apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ULieDefs.lean#L56-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ULieDefs.lean#L56-L56

import Mathlib
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_59.hex_76.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ULieDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open GlobalTheory.Orb (archMat)
open GlobalTheory GlobalTheory.ULie
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J} {w : InfinitePlace F}

theorem GlobalTheory.ULie.rtU_apply (h : IsCMExt F E σ) (a x : GAd σ J) (f : SmU σ J) : (rtU J h a f).1 x = f.1 (x * a) := by sorry

attribute [defeq] GlobalTheory.ULie.rtU_apply

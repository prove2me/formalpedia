-- Prove2me | Theorems.hex_64.hex_4b.Thm_GlobalTheory_LocalWittFree_exists_smul_ratTup_eq
-- name    : GlobalTheory.LocalWittFree.exists_smul_ratTup_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:36:23.66695+00:00
-- url     : https://prove2.me/theorems/644b32bb-b11c-5d05-82da-f40de2d7ef07
-- title:
--   Local Witt Free: exists smul rat Tup eq
-- statement:
--   The Local Witt Free construction uses the exists smul rat Tup eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSmulLocalWittFreeTupleGram.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSmulLocalWittFreeTupleGram.lean#L12-L28

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_26.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendFreeTupleGramHermitianFrameStatement
import Definitions.hex_7f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardFrameGramDetNeZero
import Definitions.hex_54.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmulRatTupEq
import Definitions.hex_1b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmulLocalWittFreeTupleGram
import Theorems.hex_68.hex_1a.Thm_GlobalTheory_LocalWittND_exists_smul_ratTup_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.LocalWittFree

theorem GlobalTheory.LocalWittFree.exists_smul_ratTup_eq : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (v : HeightOneSpectrum (𝓞 F)), ∀ (r : ℕ) (P : Frame E n r) (T : F), P.IsStd σ J T → ∀ y : Fin (r + 1) → Fin n → Fv F v ⊗[F] E, LinearIndependent (Fv F v ⊗[F] E) y → gramR (Fv F v) σ J y = (gramE σ J (F0 P)).map (inclR (Fv F v)) → ∃ g : HA (Fv F v) σ J, g • ratTup (Fv F v) (F0 P) = y := by sorry

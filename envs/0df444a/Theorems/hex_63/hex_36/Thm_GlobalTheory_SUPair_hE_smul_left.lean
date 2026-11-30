-- Prove2me | Theorems.hex_63.hex_36.Thm_GlobalTheory_SUPair_hE_smul_left
-- name    : GlobalTheory.SUPair.hE_smul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:44:13.503701+00:00
-- url     : https://prove2.me/theorems/6336541e-1785-5d46-b81f-e4ee3bbf9a9d
-- title:
--   SUPair: h E smul left
-- statement:
--   The SUPair construction uses the h E smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiReflectionPairTruncationMemClosure.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiReflectionPairTruncationMemClosure.lean#L30-L31

import Mathlib
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMemSUAdelic
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_30.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiReflectionPairTruncationMemClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SUPair
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ}
  (J : Matrix (Fin M) (Fin M) E)

theorem GlobalTheory.SUPair.hE_smul_left (t : E) (a v : Fin M → E) : hE σ J (t • a) v = σ t * hE σ J a v := by sorry

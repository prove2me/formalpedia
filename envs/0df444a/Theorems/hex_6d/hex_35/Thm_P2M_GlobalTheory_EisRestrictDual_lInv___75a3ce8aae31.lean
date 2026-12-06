-- Prove2me | Theorems.hex_6d.hex_35.Thm_P2M_GlobalTheory_EisRestrictDual_lInv___75a3ce8aae31
-- name    : P2M_GlobalTheory_EisRestrictDual_lInv___75a3ce8aae31
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:01:53.269429+00:00
-- url     : https://prove2.me/theorems/6d35414b-d1f2-5318-a847-8a57a30b051f
-- title:
--   P2 M Global Theory Eis Restrict Dual l Inv   75a3ce8aae31: P2 M Global Theory Eis Restrict Dual l Inv   75a3ce8aae31
-- statement:
--   The P2 M Global Theory Eis Restrict Dual l Inv   75a3ce8aae31 construction uses the P2 M Global Theory Eis Restrict Dual l Inv   75a3ce8aae31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLatticeSelfDual.lean#L143-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictedLatticeSelfDual.lean#L143-L145

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisRestrictDual
open GlobalTheory.EisMidHt (firstColumn)
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (X Y : Matrix (Fin n) (Fin (r + 1)) E)

theorem P2M_GlobalTheory_EisRestrictDual_lInv___75a3ce8aae31 (u : Fin (dim σ J X Y) → E) : lInv σ J X Y (ι σ J X Y u) = u := by sorry

alias «GlobalTheory».«EisRestrictDual».«lInv_ι» := P2M_GlobalTheory_EisRestrictDual_lInv___75a3ce8aae31

-- Prove2me | Theorems.hex_cb.hex_2a.Thm_P2M_GlobalTheory_IdTorus_diagonal_sub_one__2058c6b88ff8
-- name    : P2M_GlobalTheory_IdTorus_diagonal_sub_one__2058c6b88ff8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:00:21.599294+00:00
-- url     : https://prove2.me/theorems/cb2aeea9-7366-5a2f-82e2-0373db8260f1
-- title:
--   P2 M Global Theory Id Torus diagonal sub one  2058c6b88ff8: P2 M Global Theory Id Torus diagonal sub one  2058c6b88ff8
-- statement:
--   The P2 M Global Theory Id Torus diagonal sub one  2058c6b88ff8 construction uses the P2 M Global Theory Id Torus diagonal sub one  2058c6b88ff8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousSplitTorusSection.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousSplitTorusSection.lean#L23-L24

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousSplitTorusSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open Formalism.UG (cT)
open scoped TensorProduct
open GlobalTheory GlobalTheory.IdTorus
variable {A : Type} [CommRing A] {s : A →+* A} {n r : ℕ} {J : Matrix (Fin n) (Fin n) A}
  {X Y : Matrix (Fin n) (Fin r) A}

theorem P2M_GlobalTheory_IdTorus_diagonal_sub_one__2058c6b88ff8 (a : Fin r → A) : diagonal (fun i => a i - 1) = diagonal a - 1 := by sorry

alias «GlobalTheory».«IdTorus».«diagonal_sub_one'» := P2M_GlobalTheory_IdTorus_diagonal_sub_one__2058c6b88ff8

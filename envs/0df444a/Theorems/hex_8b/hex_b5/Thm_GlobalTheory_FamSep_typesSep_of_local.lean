-- Prove2me | Theorems.hex_8b.hex_b5.Thm_GlobalTheory_FamSep_typesSep_of_local
-- name    : GlobalTheory.FamSep.typesSep_of_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:51:19.703494+00:00
-- url     : https://prove2.me/theorems/8bb550bc-0143-5d3d-a5da-0ff3c7c8d628
-- title:
--   Fam Sep: types Sep of local
-- statement:
--   The Fam Sep construction uses the types Sep of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrScaleNeZeroAt.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrScaleNeZeroAt.lean#L19-L23

import Mathlib
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_07.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrScaleNeZeroAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Polynomial Formalism.BasicNotions Formalism.L2.DIV
open GlobalTheory GlobalTheory.FamSep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type}
  {m : ℕ} (A : FamIn K G Pl0 T m)

theorem GlobalTheory.FamSep.typesSep_of_local (hq : ∀ P : (A.fam.R A.fam.μ0).Pl, A.q ((A.fam.R A.fam.μ0).pl P) ≠ 0)
    (h0 : ∀ P, A.heckeR A.μ0 (P, 0) = 1) : A.fam.TypesSep := by sorry

-- Prove2me | Theorems.hex_76.hex_72.Thm_GlobalTheory_RealPar_BlockOrd_sameBlock_iff
-- name    : GlobalTheory.RealPar.BlockOrd.sameBlock_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:20:18.879436+00:00
-- url     : https://prove2.me/theorems/767221fa-4660-5501-9533-d919d91e8c05
-- title:
--   Block Ord: same Block iff
-- statement:
--   The Block Ord construction uses the same Block iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsBlockOrd.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsBlockOrd.lean#L22-L25

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Matrix
open GlobalTheory GlobalTheory.RealPar
variable {p q n : ℕ}

theorem GlobalTheory.RealPar.BlockOrd.sameBlock_iff {e : Ix p q ≃ Fin n} {ε : Fin n → Bool} (h : BlockOrd e ε) (a b : Ix p q) :
    sameBlock a b ↔ ε (e a) = ε (e b) := by sorry

-- Prove2me | Theorems.hex_90.hex_6a.Thm_GlobalTheory_TamOne_IdealLoc_mulVec_intLoc_smul
-- name    : GlobalTheory.TamOne.IdealLoc.mulVec_intLoc_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:00:43.154001+00:00
-- url     : https://prove2.me/theorems/906a72f6-b484-5e59-b0c4-7cfa677f3c5f
-- title:
--   Ideal Loc: mul Vec int Loc smul
-- statement:
--   The Ideal Loc construction uses the mul Vec int Loc smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLatticeIdealSmulMemIff.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLatticeIdealSmulMemIff.lean#L12-L17

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_2a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIdealSmulMemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOne GlobalTheory.TamOne.IdealLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.TamOne.IdealLoc.mulVec_intLoc_smul {v : HeightOneSpectrum (𝓞 F)} (N : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))
    (c : intLoc F E v) (w : Fin n → Fv F v ⊗[F] E) : N *ᵥ (c • w) = c • (N *ᵥ w) := by sorry

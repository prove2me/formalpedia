-- Prove2me | Theorems.hex_c5.hex_1f.Thm_UpperTheory_Lit_Bur_SobConj_sobCont_conj
-- name    : UpperTheory.Lit.Bur.SobConj.sobCont_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:20:26.813561+00:00
-- url     : https://prove2.me/theorems/c51fb2d7-0458-5bb8-aa2d-bd09aa9c5b04
-- title:
--   Sob Conj: sob Cont conj
-- statement:
--   The Sob Conj construction uses the sob Cont conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SobolevContOfConjGramForm.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SobolevContOfConjGramForm.lean#L8-L28

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWordTranslate
import Definitions.hex_d2.hex_bb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SobolevContOfConjGramForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.SobConj

theorem UpperTheory.Lit.Bur.SobConj.sobCont_conj {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) {J G Q Qi : Matrix (Fin n) (Fin n) ℂ} (h1 : Q * Qi = 1)
    (h2 : Qi * Q = 1) (hg : Qᴴ * J * Q = G) {l : H →ₗ[ℂ] ℂ} (hl : Sobolev₂ (lieG J) σ l) :
    Sobolev₂ (lieG G) (fun g => σ (Q * g * Qi)) l := by sorry

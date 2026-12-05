-- Prove2me | Theorems.hex_b0.hex_ae.Thm_UpperTheory_Lit_Bur_blockEmbed_conj_isUnitaryEmbedding
-- name    : UpperTheory.Lit.Bur.blockEmbed_conj_isUnitaryEmbedding
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:19:53.209637+00:00
-- url     : https://prove2.me/theorems/b0ae2f43-a8c8-5064-a25e-4867b8fd2401
-- title:
--   Bur: block Embed conj is Unitary Embedding
-- statement:
--   The Bur construction uses the block Embed conj is Unitary Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/BlockEmbedConjIsUnitaryEmbedding.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/BlockEmbedConjIsUnitaryEmbedding.lean#L72-L73

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_54.hex_7d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BlockEmbedConjIsUnitaryEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
noncomputable section
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
set_option maxHeartbeats 1000000

theorem UpperTheory.Lit.Bur.blockEmbed_conj_isUnitaryEmbedding : ∀ {m r : ℕ} {J Q Qi : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ} {F : Matrix (Fin (2 * r + m + 1)) (Fin m) ℂ} {A Ai s : Matrix (Fin m) (Fin m) ℂ} (h1 : Q * Qi = 1) (h2 : Qi * Q = 1) (hg : Qᴴ * J * Q = Formalism.QuantumDeterminants.Hpk m r) (hF : Q * colW m r = F * A) (hA : A * Ai = 1), IsEmb J F (Q * PI.UpqRep.blockW m r s * Qi) (A * s * Ai) := by sorry

-- Prove2me | Theorems.hex_4f.hex_08.Thm_GlobalTheory_T_padic_embedding_of_dvr
-- name    : GlobalTheory.T.padic_embedding_of_dvr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:30:44.634663+00:00
-- url     : https://prove2.me/theorems/4f083065-d4f5-59a9-b664-af04597cda79
-- title:
--   T: padic embedding of dvr
-- statement:
--   The T construction uses the padic embedding of dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicEmbeddingOfDvrStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicEmbeddingOfDvrStatement.lean#L7-L8

import Mathlib
import Definitions.hex_35.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingOfDvr
import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_48.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingOfDvrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.padic_embedding_of_dvr : ∀ {K : Type} [Field K] [NumberField K] (pl : HeightOneSpectrum (𝓞 K)) (p : ℕ) [Fact p.Prime], (p : 𝓞 K) ∈ pl.asIdeal → ∀ (T : CDVR) (io : K →+* T.Fr) (e : ℕ), OverLa pl T.V io e → T.FinRes → ∃ jm : T.Fr →+* ℂ_[p], ∀ z : T.Fr, z ≠ 0 → ‖jm z‖ = (p : ℝ) ^ (-((vV T.V z : ℝ) / (vV T.V (io (p : K)) : ℝ))) := by sorry

-- Prove2me | Theorems.hex_77.hex_79.Thm_GlobalTheory_Published_StrongApprox_not_isCompact_split
-- name    : GlobalTheory.Published.StrongApprox.not_isCompact_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:11:33.528338+00:00
-- url     : https://prove2.me/theorems/7779f38d-06d5-5203-9acd-b777a9bbcdba
-- title:
--   Strong Approx: not is Compact split
-- statement:
--   The Strong Approx construction uses the not is Compact split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NotIsCompactUnivFv.lean#L160-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NotIsCompactUnivFv.lean#L160-L231

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.Published.StrongApprox.not_isCompact_split (σ : E →ₐ[F] E) {M : ℕ} {J : Matrix (Fin M) (Fin M) E} (hM : 2 ≤ M)
    (hJ : IsHermND σ J) (v : HeightOneSpectrum (𝓞 F)) (ε : AF F) (hε : evalV F v (sndA F ε) = 1)
    (e : AF F ⊗[F] E) (he : e * e = e) (hec : e * sigR (AF F) σ e = 0)
    (hsum : e + sigR (AF F) σ e = algebraMap (AF F) (AF F ⊗[F] E) ε) : ¬ IsCompact (SUSupp σ J ε) := by sorry

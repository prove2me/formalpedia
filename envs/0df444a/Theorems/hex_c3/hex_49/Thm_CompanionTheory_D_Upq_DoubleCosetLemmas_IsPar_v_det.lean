-- Prove2me | Theorems.hex_c3.hex_49.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_IsPar_v_det
-- name    : CompanionTheory.D.Upq.DoubleCosetLemmas.IsPar.v_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:00:30.765399+00:00
-- url     : https://prove2.me/theorems/c349b642-bf45-5ac1-869e-e589b8bc5f1e
-- title:
--   Is Par: v det
-- statement:
--   The Is Par construction uses the v det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/ExtendedCharacterCongrOfTame.lean#L152-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/HeckeVectors/HeckeDoubleCosets/DoubleCosetLemmas/ExtendedCharacterCongrOfTame.lean#L152-L168

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_14.hex_8c.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterCongrOfTame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
variable {r c : ℕ} {J : Subgroup (GL (Fin (r + c)) (Cv v))}

theorem CompanionTheory.D.Upq.DoubleCosetLemmas.IsPar.v_det (hJ : IsPar v r c J) {k} (hk : k ∈ J) :
    Valued.v (bAA k.1).det = 1 ∧ Valued.v (bDD k.1).det = 1 := by sorry

-- Prove2me | Theorems.hex_8d.hex_7e.Thm_GlobalTheory_AlgDirMom_embV_natCast_smul
-- name    : GlobalTheory.AlgDirMom.embV_natCast_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:13:31.901373+00:00
-- url     : https://prove2.me/theorems/8d7e72b7-1bf6-5a8e-adec-7d6b4a30957b
-- title:
--   Alg Dir Mom: emb V nat Cast smul
-- statement:
--   The Alg Dir Mom construction uses the emb V nat Cast smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraicDirectionScaledEmbedding.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraicDirectionScaledEmbedding.lean#L82-L86

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
import Definitions.hex_59.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicDirectionScaledEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.AlgDirMom

theorem GlobalTheory.AlgDirMom.embV_natCast_smul {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) {N N' : ℕ} (n : ℕ)
    (y : Matrix (Fin N') (Fin N) D.host.E) :
    embV D B.tor ((n : D.host.E) • y) = (n : ℂ) • embV D B.tor y := by sorry

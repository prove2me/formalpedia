-- Prove2me | Theorems.hex_c6.hex_0c.Thm_Formalism_L2_Pj_evRp_emb
-- name    : Formalism.L2.Pj.evRp_emb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:29:49.561161+00:00
-- url     : https://prove2.me/theorems/c60c871e-4ba9-5403-bae1-d1c9aae18f10
-- title:
--   Pj: ev Rp emb
-- statement:
--   The Pj construction uses the ev Rp emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ValuedUnif.lean#L199-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ValuedUnif.lean#L199-L212

import Definitions.hex_e2.hex_12.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPt
import Definitions.hex_9c.hex_13.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValuedUnif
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
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain WithZero
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j}
variable {X' : PJ D B P j} (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ) {Fd : Type} [Field Fd]
  (kap : Kp X' la N →+* Fd) (χ : X'.Forms →+* Fd)
  (hχ : ∀ (a : B.KO) (f : X'.Forms),
    χ (a • f) = kap (algebraMap (X'.Kl la) (Kp X' la N) (algebraMap B.KO (X'.Kl la) a)) * χ f)

theorem Formalism.L2.Pj.evRp_emb (F : X'.Forms) : evRp la N kap χ hχ (emb X' la N F) = χ F := by sorry

-- Prove2me | Theorems.hex_94.hex_4f.Thm_Formalism_L2_Ker_KS_ambOf_reBase
-- name    : Formalism.L2.Ker.KS.ambOf_reBase
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:25:02.396215+00:00
-- url     : https://prove2.me/theorems/944f8a43-3a9c-5d30-aec6-cbeeb1bc42b5
-- title:
--   KS: amb Of re Base
-- statement:
--   The KS construction uses the amb Of re Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/IsTorsionPointStandardCM.lean#L76-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/IsTorsionPointStandardCM.lean#L76-L80

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_fb.hex_a4.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_HalfPeriodStandardCM
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_35.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IsTorsionPointStandardCM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions Formalism.L2.Col
open Formalism.L2.Th1.H (cmL CmOK kernel4 F0 stdLat alphaQ)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem Formalism.L2.Ker.KS.ambOf_reBase {X : Fields} (s : Seam D X) (B : Base D cc δ) (L' : PeriodPair) (hl : L'.lattice.toAddSubgroup = TaylorLogMetric.lamOf D cc δ) (ω₀' : ℂ)
    (ht : GL3Theta.IsTwoTorsionPointUnkilled D (TaylorLogMetric.lamOf D cc δ) (ω₀' / 2)) (hω : (B.ω₀ - ω₀') / 2 ∈ L'.lattice) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) :
    (ambOf s B χ cD : Amb X) = ambOf s (reBase B L' hl ω₀' ht) χ cD := by sorry

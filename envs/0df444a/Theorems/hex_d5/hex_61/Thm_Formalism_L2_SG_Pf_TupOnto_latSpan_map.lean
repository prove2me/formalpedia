-- Prove2me | Theorems.hex_d5.hex_61.Thm_Formalism_L2_SG_Pf_TupOnto_latSpan_map
-- name    : Formalism.L2.SG.Pf.TupOnto.latSpan_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:53:30.424237+00:00
-- url     : https://prove2.me/theorems/d5614880-832f-55b6-be6c-95cfc01407a3
-- title:
--   Tup Onto: lat Span map
-- statement:
--   The Tup Onto construction uses the lat Span map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L221-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L221-L235

import Mathlib
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_32.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOnto
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
open Formalism.L2.SG.Saturated

theorem Formalism.L2.SG.Pf.TupOnto.latSpan_map (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) (e : Fin r → S.V)
    (φ : S.V →ₗ[E] S.V) (M : Matrix (Fin r) (Fin r) E) (hM : Good aa M) (hφ : ∀ j, φ (e j) = ∑ c, M c j • e c)
    {y : S.V} (hy : y ∈ latSpan aa e) : φ y ∈ latSpan aa e := by sorry

-- Prove2me | Theorems.hex_83.hex_63.Thm_P2M_Formalism_L2_SG_Pf_TupOnto_nilF_f__4566b4a25c3c
-- name    : P2M_Formalism_L2_SG_Pf_TupOnto_nilF_f__4566b4a25c3c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:52:32.895364+00:00
-- url     : https://prove2.me/theorems/836352a9-ea0d-5d2e-a41b-b8ce642dcf6e
-- title:
--   P2 M Formalism L2 SG Pf Tup Onto nil F f  4566b4a25c3c: P2 M Formalism L2 SG Pf Tup Onto nil F f  4566b4a25c3c
-- statement:
--   The P2 M Formalism L2 SG Pf Tup Onto nil F f  4566b4a25c3c construction uses the P2 M Formalism L2 SG Pf Tup Onto nil F f  4566b4a25c3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L402-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupOnto.lean#L402-L405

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

theorem P2M_Formalism_L2_SG_Pf_TupOnto_nilF_f__4566b4a25c3c (e a f : Fin r → S.V) (s : Matrix (Fin r) (Fin r) E)
    (hef : ∀ c b, S.hT (e c) (f b) = if c = b then 1 else 0) (b : Fin r) (ha : ∀ c, S.hT (a c) (f b) = 0) :
    nilF e a s (f b) = a b + ∑ c, s c b • e c := by sorry

alias «Formalism».«L2».«SG».«Pf».«TupOnto».«nilF_f'» := P2M_Formalism_L2_SG_Pf_TupOnto_nilF_f__4566b4a25c3c

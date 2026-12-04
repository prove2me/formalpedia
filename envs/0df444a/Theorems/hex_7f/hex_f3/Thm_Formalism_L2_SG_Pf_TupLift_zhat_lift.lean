-- Prove2me | Theorems.hex_7f.hex_f3.Thm_Formalism_L2_SG_Pf_TupLift_zhat_lift
-- name    : Formalism.L2.SG.Pf.TupLift.zhat_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:00:15.966032+00:00
-- url     : https://prove2.me/theorems/7ff3c613-f230-59d8-ac0c-37614e26d48b
-- title:
--   Tup Lift: zhat lift
-- statement:
--   The Tup Lift construction uses the zhat lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupLift.lean#L129-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/TupLift.lean#L129-L142

import Mathlib
import Definitions.hex_04.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOrb
import Definitions.hex_41.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupGlob
import Definitions.hex_94.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_DiffIdealNeBot
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupLift
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Pf.TupOrb
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.L2.SG.Pf.TupLift.zhat_lift {T T' : E} (F : LFlag S r T) (F₁ : LFlag S r T') {ν m : S.V ≃ₗ[E] S.V}
    (hiso : ∀ x y, S.hT (ν x) (ν y) = S.hT x y) {U U' : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
    (hνF : ∀ b, ν (frame F b) = ∑ c, U c b • frame F c) (hmF : ∀ b, m (frame F₁ b) = ∑ c, U' c b • frame F₁ c)
    (a b : Fin (r + 1)) :
    S.hT (frame F a) (ν⁻¹ (m (frame F₁ b))) = (U.conjTranspose * ZhatL F F₁ * U') a b := by sorry

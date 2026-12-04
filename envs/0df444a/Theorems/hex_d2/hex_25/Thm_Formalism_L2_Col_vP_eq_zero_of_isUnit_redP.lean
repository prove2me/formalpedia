-- Prove2me | Theorems.hex_d2.hex_25.Thm_Formalism_L2_Col_vP_eq_zero_of_isUnit_redP
-- name    : Formalism.L2.Col.vP_eq_zero_of_isUnit_redP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:11:28.901741+00:00
-- url     : https://prove2.me/theorems/d225f856-db9c-596e-8029-494781b69f58
-- title:
--   Col: v P eq zero of is Unit red P
-- statement:
--   The Col construction uses the v P eq zero of is Unit red P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionExistsInLatticeStabilizerHolds.lean#L26-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionExistsInLatticeStabilizerHolds.lean#L26-L48

import Definitions.hex_0a.hex_77.Def_Formalism_LocalToGlobal_Columns_OcbPhiFIdxFPos
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.vP_eq_zero_of_isUnit_redP (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {u : E} (hI : IntAt P u)
    (hU : IsUnit (redP P u)) : LocE.vP P q u = 0 := by sorry
